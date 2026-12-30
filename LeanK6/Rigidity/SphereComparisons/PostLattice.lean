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

public import LeanK6.Rigidity.SphereComparisons.BendAction
public import LeanK6.InvariantTensors.Contractions.Units

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 5500
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4800

/-!
§5.1. Passing from the sphere to a simple multiplicity space. The projection in the
arithmetic certificate is the cup retraction followed by unbending and taking
coordinates.
-/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps LeanK6.TraceBounds.AntipodeTrace
open LeanK6.PeriodMaps.Padding LeanK6.PeriodMaps.FourFaces

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J] {n : ℕ} {d : Fin n → ℕ}
  (e : J ≃ₐ[k] SplitAlg k d) (T : Crossing k J)

theorem exists_positive_pure_power (w : List (Fin n)) (g : DiskBraids.colored w) :
    ∃ l : ℕ, 0 < l ∧ g ^ l ∈ DiskBraids.pure (DiskBraids.colored w) := by
  let N := DiskBraids.ordered w.length
  letI : Finite (DiskBraids.Disk w.length ⧸ N) := DiskBraids.quotient_finite w.length
  let t := QuotientGroup.mk' N g.val
  refine ⟨orderOf t, orderOf_pos t, ?_⟩
  change (g ^ orderOf t).val ∈ N
  rw [Subgroup.coe_pow, ← QuotientGroup.eq_one_iff]
  change QuotientGroup.mk' N (g.val ^ orderOf t) = 1
  rw [map_pow]
  exact pow_orderOf_eq_one t

theorem padded_coordinates {s : ℕ} {E : Type*}
    [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    (A : Matrix (Fin s) (Fin s) k) (p : Padded A E)
    (hu : Function.Injective p.U) :
    Nonempty (Padded A (Fin (finrank k E) → k)) := by
  let u := (finBasis k E).equivFun
  have h : StableLattice p.U := ⟨p.S, p.fg, p.spans, p.stable⟩
  have hinj : Function.Injective (u.conj p.U) := by
    intro x y hxy
    exact u.symm.injective (hu (u.injective hxy))
  have ht := h.quotient u.toLinearMap u.surjective hinj (fun x => by
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply])
  obtain ⟨S, fg, span, stable⟩ := ht
  refine ⟨u.conj p.U, S, fg, span, stable, p.proj.comp u.symm.toLinearMap,
    p.onto.comp u.symm.surjective, ?_⟩
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply, p.commute]

def HighLattice (m : ℕ) : Prop :=
  ∀ w : List (Fin n), (∀ i, m ≤ tally w i) →
    ∀ u : DiskBraids.colored w, StableLattice (artinAction e T w u)

variable [∀ i, NeZero (d i)] (hs : Function.Involutive (HopfAlgebra.antipode k (A:=J)))
  (H : Integral k J) (m : ℕ) (high : HighLattice e T m)

include hs H high in
theorem post_padded (w : List (Fin n)) (g : DiskBraids.colored w)
    (i : Fin n) {s : ℕ}
    (b : Basis (Fin s) k (intertwinerSpace e i (word e w).act)) :
    ∃ q : ℕ, Nonempty (Padded (LinearMap.toMatrix b b (postcompositionAction e T i w g))
      (Fin q → k)) := by
  let p := w ++ [duality e hs i]
  let u := padBraid (letter e) T w [duality e hs i] g
  obtain ⟨q, count, a, r, inv, commute⟩ :=
    direct_summand (letter e) T p H (partner e hs) m
  let v := padBraid (letter e) T p q u
  let U := artinAction e T (p ++ q) v
  have hinj : Function.Injective U :=
    ((Module.End.isUnit_iff _).mp ((Group.isUnit v).map (artinAction e T (p ++ q)))).injective
  obtain ⟨S, fg, span, stable⟩ := high (p ++ q) count v
  let B := multiplicityToInvariants e hs i w
  let P := b.equivFun.toLinearMap.comp (B.symm.toLinearMap.comp r)
  have surj : Function.Surjective P :=
    b.equivFun.surjective.comp (B.symm.surjective.comp inv.surjective)
  have hP (x : invSpace (word e (p ++ q)).act) :
      P (U x) = (LinearMap.toMatrix b b (postcompositionAction e T i w g)).mulVec (P x) := by
    have hU : r (U x) = artinAction e T p u (r x) := (commute u).2 x
    have hB : B.symm (artinAction e T p u (r x)) =
        postcompositionAction e T i w g (B.symm (r x)) := by
      apply B.injective
      rw [LinearEquiv.apply_symm_apply]
      exact (congrArg (artinAction e T p u) (B.apply_symm_apply (r x)).symm).trans
        (multiplicityToInvariants_action e T hs i w g (B.symm (r x)))
    change b.equivFun (B.symm (r (U x))) =
      (LinearMap.toMatrix b b (postcompositionAction e T i w g)).mulVec (b.equivFun (B.symm (r x)))
    rw [hU, hB]
    exact (LinearMap.toMatrix_mulVec_repr b b (postcompositionAction e T i w g) (B.symm (r x))).symm
  let h : Padded (LinearMap.toMatrix b b (postcompositionAction e T i w g))
      (invSpace (word e (p ++ q)).act) := ⟨U, S, fg, span, stable, P, surj, hP⟩
  exact ⟨_, padded_coordinates _ h hinj⟩

include hs H high in
theorem post_pure_padded (w : List (Fin n)) (g : DiskBraids.colored w)
    (s : Fin n → ℕ)
    (b : ∀ i, Basis (Fin (s i)) k (intertwinerSpace e i (word e w).act)) :
    ∃ (l : ℕ) (q : Fin n → ℕ), 0 < l ∧ g ^ l ∈ DiskBraids.pure (DiskBraids.colored w) ∧
      ∀ i, Nonempty (Padded ((LinearMap.toMatrix (b i) (b i) (postcompositionAction e T i w g)) ^ l)
        (Fin (q i) → k)) := by
  obtain ⟨l, hl, pure⟩ := exists_positive_pure_power w g
  choose q hq using fun i => post_padded e T hs H m high w (g ^ l) i (b i)
  refine ⟨l, q, hl, pure, fun i => ?_⟩
  rw [LinearMap.toMatrix_pow, ← map_pow]
  exact hq i

end LeanK6.ColoredSpheres.Braid.RibbonOperators
end
