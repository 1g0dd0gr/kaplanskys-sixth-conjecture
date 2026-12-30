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
public import LeanK6.SphereIntegrality.NormDeformations.Presents
public import LeanK6.SphereIntegrality.NormDeformations.Symmetric
public import LeanK6.SphereIntegrality.NormDeformations.Transport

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

abbrev meters (p : X → Fin n → ℝ) (B : X → IsoMat n K) {θ : ℕ → ℝ} (t : ∀ i, 0 ≤ θ i) :=
  fun i => estimate p B (t i)

theorem Presents.changeBasis (u : Presents (fun i => (U i).val) Z) (B : X → IsoMat n K)
    (x y : X) : Presents (fun i => frame B x y (U i)) (change B x y Z) :=
  ((Presents.constant (B x).val).mul u).mul (Presents.constant ((B y)⁻¹).val)

theorem unframe (h : Presents (fun i => frame B x y (U i)) Z) :
    Presents (fun i => (U i).val)
      (embed K n ((B x)⁻¹).val * Z * embed K n (B y).val) := by
  apply (((Presents.constant ((B x)⁻¹).val).mul h).mul (Presents.constant (B y).val)).congr
  intro i
  rw [frame,← mul_assoc,← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul,
    mul_assoc,← map_mul,Units.inv_mul,map_one,mul_one]

theorem present_val (h : Germ.Uniform (meters p B t) x y U) :
    ∃ Z, Presents (fun i => (U i).val) Z ∧ eval Z = 1 ∧
      Control θ (p x) (p y) (change B x y Z) := by
  obtain ⟨a,e⟩ := h
  have b (i) : Reach p B (θ i) x y a (U i) := e i
  have ev (i) : value K n (frame B x y (U i)) = (B x).val * ((B y)⁻¹).val := by
    rw [frame,map_mul,map_mul,(b i).1,mul_one,value_put,value_put]
  obtain ⟨Z,hZ⟩ := present (fun i => (b i).2.1.1) ev
  have q := unframe hZ
  exact ⟨_,q,(q.base 0).symm.trans (b 0).1,
    (q.changeBasis B x y).control (fun i => (b i).2.1.2)⟩

theorem present_unit (h : Germ.Uniform (meters p B t) x y U) :
    ∃ Z : IsoMat n (Coeff K), Presents (fun i => (U i).val) Z.val ∧
      Link θ p B x y Z ∧ Link θ p B y x Z⁻¹ := by
  have hi : Germ.Uniform (meters p B t) y x U⁻¹ := by
    obtain ⟨a,e⟩ := h
    exact ⟨a,fun i => (meters p B t i).inv (e i)⟩
  obtain ⟨Z,pz,vz,cz⟩ := present_val h
  obtain ⟨W,pw,vw,cw⟩ := present_val hi
  have zw : Z * W = 1 := by
    have one := (pz.mul pw).congr (V := fun _ => 1) (fun i => Units.mul_inv (U i))
    exact one.unique Presents.one
  have wz : W * Z = 1 := by
    have one := (pw.mul pz).congr (V := fun _ => 1) (fun i => Units.inv_mul (U i))
    exact one.unique Presents.one
  exact ⟨⟨Z,W,zw,wz⟩,pz,⟨vz,cz⟩,⟨vw,cw⟩⟩

theorem close_eq (h : Germ.Close (meters p B t) x y U V)
    (u : Presents (fun i => (U i).val) Z) (v : Presents (fun i => (V i).val) W)
    (e : eval Z = eval W) : Z = W := by
  obtain ⟨a,b⟩ := h
  have eq : change B x y Z = change B x y W := by
    apply (u.changeBasis B x y).eq_close (v.changeBasis B x y) _ (a := a) (p := p x) (q := p y) b
    simp only [change,map_mul,e]
  have cancel (T : Sq n (Coeff K)) :
      embed K n ((B x)⁻¹).val * change B x y T * embed K n (B y).val = T := by
    rw [change,← mul_assoc,← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul,
      mul_assoc,← map_mul,Units.inv_mul,map_one,mul_one]
  exact (cancel Z).symm.trans (by rw [eq,cancel])

end Tilt
end SphereIntegrality
end
