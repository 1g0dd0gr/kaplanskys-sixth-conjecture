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
public import LeanK6.SphereIntegrality.NormDeformations.Classes
public import LeanK6.SphereIntegrality.IntegralModels.Neighborhood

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

theorem act_presents (A : Γ →* Sq n K) (g : Γ) :
    Presents (fun _ => (act A g).val) (acting A g).val := Presents.constant (A g)

theorem conjugate_presents (A : Γ →* Sq n K) (g : Γ)
    (h : Presents (fun i => (U i).val) P.val) :
    Presents (fun i => (act A g * U i * (act A g)⁻¹).val)
      (acting A g * P * (acting A g)⁻¹).val := by
  have a := ((act_presents A g).mul h).mul (act_presents A g⁻¹)
  simp only [map_inv] at a
  exact a

theorem close_mul {R : IsoMat n (Coeff K)} {W : ℕ → IsoMat n (Series K)}
    (h : Germ.Close (meters p B t) x z (U * V) W)
    (u : Presents (fun i => (U i).val) P.val) (v : Presents (fun i => (V i).val) Q.val)
    (w : Presents (fun i => (W i).val) R.val)
    (pu : eval P.val = 1) (qv : eval Q.val = 1) (rw : eval R.val = 1) :
    R = P * Q := by
  apply Eq.symm
  apply Units.ext
  apply close_eq h (u.mul v) w
  rw [map_mul,pu,qv,rw,mul_one]

theorem close_action (g : Γ)
    (h : Germ.Close (meters p B t) (g • x) (g • y) V
      (fun i => act A g * U i * (act A g)⁻¹))
    (u : Presents (fun i => (U i).val) P.val) (v : Presents (fun i => (V i).val) Q.val)
    (pu : eval P.val = 1) (qv : eval Q.val = 1) :
    Q * acting A g = acting A g * P := by
  apply eq_mul_inv_iff_mul_eq.mp
  apply Units.ext
  apply close_eq h v (conjugate_presents A g u)
  rw [qv,Units.val_mul,Units.val_mul,map_mul,map_mul,pu,mul_one,← map_mul,Units.mul_inv,map_one]

open LeanK6.PeriodMaps.Spheres

theorem lift_step [TopologicalSpace X] {L : Germ.Motion Γ X (IsoMat n (Series K))}
    (F : Germ.Approximate (meters p B t) L) :
    ∃ τ : Step X (IsoMat n (Coeff K)), ∀ x y, Germ.Uniform (meters p B t) x y (F.T x y) →
      Presents (fun i => (F.T x y i).val) (τ.val x y).val ∧
      Link θ p B x y (τ.val x y) ∧ Link θ p B y x (τ.val x y)⁻¹ := by
  classical
  have ex (x y) : ∃ Z : IsoMat n (Coeff K), Germ.Uniform (meters p B t) x y (F.T x y) →
      Presents (fun i => (F.T x y i).val) Z.val ∧ Link θ p B x y Z ∧ Link θ p B y x Z⁻¹ := by
    by_cases h : Germ.Uniform (meters p B t) x y (F.T x y)
    · obtain ⟨Z,q⟩ := present_unit h
      exact ⟨Z,fun _ => q⟩
    · exact ⟨1,fun q => (h q).elim⟩
  choose Z hz using ex
  refine ⟨⟨Z,?_⟩,hz⟩
  · intro x
    filter_upwards [F.law x,(F.bound x).eventually_nhds] with y h k
    filter_upwards [h,k,F.bound y] with z l u v
    have xy := hz _ _ k.self_of_nhds
    have xz := hz _ _ u
    have yz := hz _ _ v
    exact close_mul l xy.1 yz.1 xz.1 xy.2.1.1 yz.2.1.1 xz.2.1.1

theorem exact_transport [TopologicalSpace X] [ContinuousConstSMul Γ X]
    (F : Germ.Approximate (meters p B t) (Germ.stationary (act A))) :
    Nonempty (Transport A θ p B) := by
  obtain ⟨τ,hz⟩ := lift_step F
  refine ⟨τ,?_,?_⟩
  · intro g x
    filter_upwards [F.equiv g x,F.bound x,((continuous_const_smul g).tendsto x).eventually
      (F.bound (g • x))] with y e u v
    have a := hz _ _ u
    have b := hz _ _ v
    exact close_action g e a.1 b.1 a.2.1.1 b.2.1.1
  · intro x
    filter_upwards [F.bound x] with y h using (hz _ _ h).2

end Tilt
end SphereIntegrality
end
