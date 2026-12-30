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
public import LeanK6.SphereIntegrality.NormDeformations.Fiber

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

variable {L : Germ.Motion Γ X (IsoMat n (Series K))}
    {R : Γ → X → IsoMat n (Coeff K)}

open LeanK6.PeriodMaps Spheres

structure Lifted (θ : ℕ → ℝ) (p : X → Fin n → ℝ) (B : X → IsoMat n K)
    (A : Γ →* Sq n K) (L : Germ.Motion Γ X (IsoMat n (Series K))) : Prop where
  base : ∀ g x i, value K n (L.val g x i).val = A g
  bd : ∀ g x i, Range p B (θ i) (g • x) x 0 (L.val g x i)
  law : ∀ g h x (i : ℕ), Error p B ((g*h) • x) x (-↑i)
    (L.val (g*h) x i) (L.val g (h • x) i * L.val h x i)

namespace Lifted
variable (m : Lifted θ p B A L)
include m

theorem records : ∃ R, RecordsAction θ p B A L R := by
  choose R h using fun g x => record (m.bd g x) (m.base g x)
  exact ⟨R,h⟩

theorem symmetry [TopologicalSpace X] (g : Γ) (i : ℕ) {F : Germ (meters p B t i) (-↑i)}
    (h : ∀ x, ∀ᶠ y in 𝓝 x, Error p B (g • x) (g • y) (-↑i) (F.F (g • x) (g • y))
      (L.val g x i * F.F x y * (L.val g y i)⁻¹)) :
    F.Symmetry (g • ·) (fun x => L.val g x i) := by
  have rev (y : X) : Range p B (θ i) y (g • y) 0 (L.val g y i)⁻¹ :=
    ⟨(m.bd g y i).2,by rw [inv_inv]; exact (m.bd g y i).1⟩
  refine ⟨?_,?_,h⟩
  · intro x y a U hu
    change Reach p B (θ i) x y a U at hu
    refine ⟨?_,?_⟩
    · rw [Units.val_mul,Units.val_mul,map_mul,map_mul,hu.1,mul_one,m.base,
        ← m.base g y i,← map_mul,Units.mul_inv,map_one]
    · simpa only [zero_add,add_zero] using ((m.bd g x i).mul hu.2).mul (rev y)
  · intro x y a U V hu
    change Error p B x y a U V at hu
    have e := (hu.left (m.bd g x i)).right (rev y)
    rw [zero_add,add_zero] at e
    exact e

theorem tilts [TopologicalSpace X] [PreconnectedSpace X] [ContinuousConstSMul Γ X]
    {S N : Type} [TopologicalSpace S] [Group N] [MulAction N S]
    [SimplyConnectedSpace S] [LocallyPathConnectedSpace S] {π : S → X} (cov : Paving π N)
    (o : X) (F : Germ.Approximate (meters p B t) L)
    (ht : Tendsto θ atTop (𝓝 0)) : HasTilts A ∅ := by
  obtain ⟨τ,hz⟩ := lift_step F
  obtain ⟨R,r⟩ := m.records
  have eq (g : Γ) (x : X) :
      ∀ᶠ y in 𝓝 x, τ.val (g • x) (g • y) * R g y = R g x * τ.val x y := by
    filter_upwards [F.equiv g x,F.bound x,((continuous_const_smul g).tendsto x).eventually
      (F.bound (g • x))] with y e u v
    have a := hz _ _ u
    have b := hz _ _ v
    exact records_equiv r g x y e a.1 b.1 a.2.1.1 b.2.1.1
  have mul (g h : Γ) (x : X) : R (g*h) x = R g (h • x) * R h x := by
    apply records_product (t := t) r
    exact ⟨0,fun i => by rw [add_zero]; exact m.law g h x i⟩
  obtain ⟨f,hf,ho⟩ := flat_of_paving τ cov o
  have rel := all_of_flat τ hf (Link θ p B) (fun _ _ _ _ _ => Link.mul)
    (fun x => (F.bound x).mono fun y e => (hz x y e).2) o ho
  obtain ⟨Y,hY⟩ := monodromy τ R eq hf o ho mul
  apply hasTilts A ((Units.coeHom _).comp Y) _ ht (p o) (B o)
  · intro g
    change Control θ _ _ (change B o o (Y g).val)
    rw [hY,Units.val_mul,← change_mul (y := g • o)]
    exact (rel _).2.mul (r _ _).wt
  · intro g
    change eval (Y g).val = A g
    rw [hY,Units.val_mul,map_mul,(rel _).1,one_mul,(r _ _).base]

end Lifted
end Tilt
end SphereIntegrality
end
