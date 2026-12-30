/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
module
public import LeanK6.SphereIntegrality.NormDeformations.Exact

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Matrix Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5700
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
variable {X K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {n : ℕ}
    {p : X → Fin n → ℝ} {B : X → IsoMat n K} {θ : ℕ → ℝ} {t : ∀ i, 0 ≤ θ i}
    {x y z : X} {U V : ℕ → IsoMat n (Series K)} {Z W : Sq n (Coeff K)}

variable {Γ : Type} [Group Γ] [MulAction Γ X] {A : Γ →* Sq n K}
    {P Q : IsoMat n (Coeff K)}

theorem present_range (h : ∀ i, Range p B (θ i) x y 0 (U i)) {D : Sq n K}
    (v : ∀ i, value K n (U i).val = D) :
    ∃ Z, Presents (fun i => (U i).val) Z ∧ eval Z = D ∧
      Control θ (p x) (p y) (change B x y Z) := by
  have ev (i) : value K n (frame B x y (U i)) = (B x).val * D * ((B y)⁻¹).val := by
    rw [frame,map_mul,map_mul,v,value_put,value_put]
  obtain ⟨Z,hZ⟩ := present (fun i => (h i).1.1) ev
  have q := unframe hZ
  exact ⟨_,q,(q.base 0).symm.trans (v 0),
    (q.changeBasis B x y).control (fun i => (h i).1.2)⟩

structure Records (θ : ℕ → ℝ) (p : X → Fin n → ℝ) (B : X → IsoMat n K)
    (x y : X) (U : ℕ → IsoMat n (Series K)) (D : Sq n K) (P : IsoMat n (Coeff K)) : Prop where
  pos : Presents (fun i => (U i).val) P.val
  neg : Presents (fun i => ((U i)⁻¹).val) (P⁻¹).val
  base : eval P.val = D
  wt : Control θ (p x) (p y) (change B x y P.val)

theorem record (h : ∀ i, Range p B (θ i) x y 0 (U i)) {D : Sq n K}
    (v : ∀ i, value K n (U i).val = D) :
    ∃ P, Records θ p B x y U D P := by
  obtain ⟨Z,hZ,e,c⟩ := present_range h v
  have r (i) : Range p B (θ i) y x 0 ((U i)⁻¹) := ⟨(h i).2,by rw [inv_inv]; exact (h i).1⟩
  have vr (i) : value K n ((U i)⁻¹).val = value K n ((U 0)⁻¹).val := by
    have e (i) : Units.map (value K n).toMonoidHom (U i) =
        Units.map (value K n).toMonoidHom (U 0) := Units.ext ((v i).trans (v 0).symm)
    change (Units.map (value K n).toMonoidHom (U i)⁻¹).val =
      (Units.map (value K n).toMonoidHom (U 0)⁻¹).val
    rw [map_inv,map_inv,e]
  obtain ⟨W,hW,_,_⟩ := present_range r vr
  have zw : Z * W = 1 :=
    ((hZ.mul hW).congr (V := fun _ => 1) (fun i => Units.mul_inv (U i))).unique Presents.one
  have wz : W * Z = 1 :=
    ((hW.mul hZ).congr (V := fun _ => 1) (fun i => Units.inv_mul (U i))).unique Presents.one
  exact ⟨⟨Z,W,zw,wz⟩,hZ,hW,e,c⟩

variable {L : Germ.Motion Γ X (IsoMat n (Series K))}
    {R : Γ → X → IsoMat n (Coeff K)}

def RecordsAction (θ : ℕ → ℝ) (p : X → Fin n → ℝ) (B : X → IsoMat n K) (A : Γ →* Sq n K)
    (L : Germ.Motion Γ X (IsoMat n (Series K))) (R : Γ → X → IsoMat n (Coeff K)) : Prop :=
  ∀ g x, Records θ p B (g • x) x (L.val g x) (A g) (R g x)

theorem records_product (r : RecordsAction θ p B A L R)
    (g h : Γ) (x : X)
    (e : Germ.Close (meters p B t) ((g*h) • x) x
      (L.val (g*h) x) (L.val g (h • x) * L.val h x)) :
    R (g*h) x = R g (h • x) * R h x := by
  apply Units.ext
  apply close_eq e (r _ _).pos ((r _ _).pos.mul (r _ _).pos)
  rw [map_mul,(r _ _).base,(r _ _).base,(r _ _).base,map_mul]

theorem records_equiv (r : RecordsAction θ p B A L R)
    (g : Γ) (x y : X)
    (e : Germ.Close (meters p B t) (g • x) (g • y) V
      (fun i => L.val g x i * U i * (L.val g y i)⁻¹))
    (u : Presents (fun i => (U i).val) P.val) (v : Presents (fun i => (V i).val) Q.val)
    (pu : eval P.val = 1) (qv : eval Q.val = 1) :
    Q * R g y = R g x * P := by
  apply eq_mul_inv_iff_mul_eq.mp
  apply Units.ext
  apply close_eq e v (((r g x).pos.mul u).mul (r g y).neg)
  rw [qv,map_mul,map_mul,pu,mul_one,(r g x).base,← (r g y).base,
      ← map_mul,Units.mul_inv,map_one]

end Tilt
end SphereIntegrality
end
