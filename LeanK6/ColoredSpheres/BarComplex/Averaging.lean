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

public import LeanK6.ColoredSpheres.BarComplex.Invariant

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# The Haar map and the radical layer of the fiber (§3.3)

The localization argument uses the Haar map, the basis indexed by simple
objects, and an invariant class in N/N² when this layer is nonzero.
-/

noncomputable section
open Module Coalgebra HopfAlgebra
namespace LeanK6.ColoredSpheres
variable {k J F : Type*} [Field k] [CharZero k] [Ring J] [HopfAlgebra k J]
  [Ring F] [Algebra k F] (ρ : J →ₐ[k] Module.End k F)

/-- Connectedness says invariants are scalars. -/
def ScalarInvariants : Prop :=
  ∀ y : F, (∀ h : J, ρ h y = counit (R := k) h • y) → ∃ c : k, y = c • (1:F)

/-- The local module condition, expressed using lifts, gives a nonzero
invariant class in each nonzero radical layer. -/
def RadicalLayer : Prop :=
  let N := Ring.jacobson F
  (∃ z ∈ N, z ∉ N*N) →
    ∃ x ∈ N, x ∉ N*N ∧ ∀ h : J, ρ h x - counit (R := k) h • x ∈ N*N

variable [Module.Finite k F] [Nontrivial F]
variable (hm : MultActionCompat ρ) (hs : Function.Involutive (antipode k (A := J)))
  (hc : ScalarInvariants ρ)

include hm hs hc in
/-- A connected algebra's Haar map is the normalized regular trace,
even before proving that the algebra is semisimple. -/
theorem haar_formula (e : J) (he : counit (R := k) e = 1)
    (hi : ∀ h : J, h*e = counit (R := k) h • e) (x : F) :
    ρ e x = ((reg k F 1)⁻¹ * reg k F x) • (1:F) := by
  have hinv (h : J) : ρ h (ρ e x) = counit (R := k) h • ρ e x := by
    rw [← mul_apply_eq_comp,← map_mul,hi,map_smul]
    rfl
  obtain ⟨c,hc'⟩ := hc _ hinv
  have h := reg_invariant ρ hm hs e x
  rw [hc',map_smul,smul_eq_mul,he,one_mul] at h
  have h1 := reg_idempotent_ne_zero k (1:F) one_ne_zero (one_mul _)
  rw [hc',← h,mul_comm c,inv_mul_cancel_left₀ h1]

include hm hs hc in
/-- A radical layer with a nonzero invariant class lifts, by exactness of
invariants, to a nonzero invariant in the radical. A connected algebra has
none, since its invariants are the scalars. -/
theorem semisimple_of_layer [IsAlgClosed k] [IsSemisimpleRing J] (hl : RadicalLayer ρ) :
    IsSemisimpleRing F := by
  let N := Ring.jacobson F
  obtain ⟨e,he,hi⟩ := normalized_integral k J
  have hN₀ (x : F) (hx : x ∈ N) (hinv : ∀ h : J, ρ h x = counit (R := k) h • x) : x = 0 := by
    obtain ⟨c,rfl⟩ := hc x hinv
    by_contra hz
    have hc0 : c ≠ 0 := fun h => hz (by rw [h,zero_smul])
    have h1 := (jacobson_iff_reg k _).mp (show c • (1:F) ∈ Ring.jacobson F from hx) (c⁻¹ • 1)
    rw [smul_mul_smul_comm,inv_mul_cancel₀ hc0,one_smul,one_mul] at h1
    exact reg_idempotent_ne_zero k (1:F) one_ne_zero (one_mul _) h1
  have hN : N ≤ N*N := by
    by_contra hne
    obtain ⟨x,hx,hout,hfixed⟩ := hl (Set.not_subset.mp hne)
    have hz : ρ e x = 0 := hN₀ _ (jacobson_stable ρ hm hs e hx) fun h => by
      rw [← mul_apply_eq_comp,← map_mul,hi,map_smul]
      rfl
    specialize hfixed e
    rw [he,one_smul,hz,zero_sub] at hfixed
    exact hout ((N*N).neg_mem_iff.mp hfixed)
  haveI : IsArtinianRing F := IsArtinianRing.of_finite k F
  apply IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
  obtain ⟨n,hn⟩ : IsNilpotent N := IsSemiprimaryRing.isNilpotent
  have hp (m : ℕ) : N ≤ N^m := by
    induction m with
    | zero => rw [Submodule.pow_zero,Ideal.one_eq_top]; exact le_top
    | succ m ih =>
      rw [Submodule.pow_succ]
      exact hN.trans (Ideal.mul_mono ih le_rfl)
  have hn' := hp n
  rw [hn] at hn'
  exact bot_unique hn'

omit [CharZero k] [Module.Finite k F] [Nontrivial F] in
/-- An invariant is fixed by the Haar integral, so it lies in the scalar
image if the Haar map on the preimage takes values there. -/
theorem scalars_of_projection {B : Type*} (u : J) (hu : counit (R := k) u = 1)
    (p : B → F) (hp : Function.Surjective p) (l : B → k)
    (hproj : ∀ x : B, l x • (1:F) = ρ u (p x)) : ScalarInvariants ρ := by
  intro y hy
  obtain ⟨x,rfl⟩ := hp y
  exact ⟨l x,by rw [hproj,hy,hu,one_smul]⟩

include hm hs in
/-- Local freeness and separability follow from a compatible fiber basis and the Haar map.
The fiber action determines the normalization of the map to R. -/
theorem localFreeSplitOfLayer [IsAlgClosed k] [IsSemisimpleRing J] (hl : RadicalLayer ρ)
    {R B P ι : Type*} [CommRing R] [IsLocalRing R] [Ring B] [Algebra R B] [Module.Finite R B]
    [Fintype ι] [DecidableEq ι] [AddCommGroup P] [Module R P]
    (u : J) (hu : counit (R := k) u = 1) (hi : ∀ h : J, h*u = counit (R := k) h • u)
    (e : Basis ι R P) (q : P →ₗ[R] B) (l : B →ₗ[R] R)
    (r : R →+* k) (p : B →+* F) (b : Basis ι k F)
    (hr : ∀ x ∈ IsLocalRing.maximalIdeal R, r x = 0)
    (hp : ∀ (c : R) (x : B), p (c • x) = r c • p x)
    (hb : ∀ i, p (q (e i)) = b i)
    (hrsur : Function.Surjective r)
    (hk : ∀ x, p x = 0 → x ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R B))
    (hproj : ∀ x : B, r (l x) • (1:F) = ρ u (p x)) :
    Function.Bijective q ∧ Nonempty (SplitMul R B) := by
  have hsurj : Function.Surjective p := by
    intro y
    choose c hc using fun i => hrsur (b.repr y i)
    refine ⟨∑ i, c i • q (e i), ?_⟩
    simp only [map_sum,hp,hc,hb]
    exact b.sum_repr _
  have hc := scalars_of_projection ρ u hu p hsurj (fun x => r (l x)) hproj
  haveI : IsSemisimpleRing F := semisimple_of_layer ρ hm hs hc hl
  apply localFreeSplitOfSemisimpleFiber k e q l r p b hr hp hb hrsur hk
  refine ⟨(reg k F 1)⁻¹, inv_ne_zero (reg_idempotent_ne_zero k 1 one_ne_zero (one_mul _)), ?_⟩
  intro x
  apply smul_left_injective k (one_ne_zero (α := F))
  dsimp only
  rw [hproj,haar_formula ρ hm hs hc u hu hi]

end LeanK6.ColoredSpheres

