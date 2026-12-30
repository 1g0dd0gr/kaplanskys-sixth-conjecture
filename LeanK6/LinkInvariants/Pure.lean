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
public import LeanK6.Rigidity.Monodromy.Eigenvalues

@[expose] public section

/-!
§5, proof of Lemma 5.1.  Restrict the application of 4.6 to the
ordered braid group. Bending adds a fixed dual label. When the resulting
list has fewer than three letters, add exactly the missing unit labels.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7800

namespace LeanK6.Divisibility
open Module Coalgebra TensorProduct
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.TraceBounds.AntipodeTrace LeanK6.GroundField
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere LeanK6.PeriodMaps.Sphere.Geo
open SphericalChart LocalSystems.Common Padding LeanK6.Ribbon
open ColoredDisk ColoredDisk.FramedLifts

theorem pad_ordered {a b : ℕ} (h : a ≤ b) :
    DiskBraids.ordered a ≤ (DiskBraids.ordered b).comap (DiskBraids.pad h) := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨i,rfl⟩
  change DiskBraids.pad h (DiskBraids.gen a i ^ 2) ∈ DiskBraids.ordered b
  by_cases hi : i + 1 < a
  · rw [map_pow, pad_gen h i hi]
    exact gen_sq i
  rw [(relations a).small i (by omega), one_pow, map_one]
  exact Subgroup.one_mem _

variable {k J : Type} [Field k] [Ring J] [HopfAlgebra k J]
    {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    (e : J ≃ₐ[k] SplitAlg k d) (T : Crossing k J)

omit [∀ i, NeZero (d i)] in
theorem pad_pure (w v : List (Fin n)) (g : DiskBraids.colored w)
    (hg : g ∈ DiskBraids.pure (DiskBraids.colored w)) :
    padBraid (letter e) T w v g ∈ DiskBraids.pure (DiskBraids.colored (w ++ v)) :=
  pad_ordered (show w.length ≤ (w ++ v).length by simp) (show g.val ∈ DiskBraids.ordered _ from hg)

/-- The simple for the counit, with a nonzero invariant in the one-letter word. -/
theorem unit_letter :
    ∃ i : Fin n, d i = 1 ∧
      (∀ a : J, LinkedPair.component e i a = counit (R := k) a • 1) ∧
      HasCup (letter e) [i] := by
  obtain ⟨i,hi,act⟩ := LinkedPair.unit_block e (Bialgebra.counitAlgHom k J)
  let x : Fin (d i) → k := 1
  have hx : x ∈ invSpace (simple e i) := by
    intro a
    change Matrix.toLinAlgEquiv' (LinkedPair.component e i a) x = _
    rw [Matrix.toLinAlgEquiv'_apply, act, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  have hy : (1:k) ∈ invSpace (RibbonOperators.trivial (J:=J)) := fun _ => rfl
  have hn : x ≠ 0 := one_ne_zero
  refine ⟨i,hi,act,⟨x ⊗ₜ[k] (1:k), InvariantIntegral.tensor_inv _ _ hx hy⟩,fun h => ?_⟩
  exact tensor_nonzero hn (one_ne_zero : (1:k) ≠ 0) (congrArg Subtype.val h)

omit [∀ i, NeZero (d i)] in
theorem unit_letters (i : Fin n) (hi : HasCup (letter e) [i]) (t : ℕ) :
    HasCup (letter e) (List.replicate t i) := by
  induction t with
  | zero => exact cup_empty _
  | succ t ih =>
    rw [List.replicate_succ]
    exact cup_append (letter e) [i] (List.replicate t i) hi ih

def PureOnLong : Prop :=
  ∀ (w : List (Fin n)), 3 ≤ w.length →
    ∀ g : DiskBraids.ordered w.length,
      UnitEigen (artinAction e T w (Subgroup.inclusion (ordered_le w) g))

/-- The inserted vector is a tensor of vectors of the counit representation. Its insertion
is injective and intertwines the action of the extension by idle strands. -/
theorem pure_on_any (units : PureOnLong e T)
    (w : List (Fin n)) (g : DiskBraids.colored w) (hg : g ∈ DiskBraids.pure (DiskBraids.colored w)) :
    UnitEigen (artinAction e T w g) := by
  by_cases hw : 3 ≤ w.length
  · exact units w hw ⟨g.val,hg⟩
  obtain ⟨i,_,_,hi⟩ := unit_letter e
  let v := List.replicate (3 - w.length) i
  have len : 3 ≤ (w ++ v).length := by
    simp only [List.length_append,v,List.length_replicate]
    omega
  obtain ⟨y,hy⟩ := unit_letters e i hi (3 - w.length)
  let A := insert_cup (letter e) w v y
  have inj : Function.Injective A := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra hn
    have hz : joinOf (letter e) w v (x.val ⊗ₜ[k] y.val) = 0 := congrArg Subtype.val hx
    exact tensor_nonzero (fun h => hn (Subtype.ext h)) (fun h => hy (Subtype.ext h))
      ((joinOf (letter e) w v).map_eq_zero_iff.mp hz)
  let u := padBraid (letter e) T w v g
  have hu := pad_pure e T w v g hg
  have commute (x) : artinAction e T (w ++ v) u (A x) = A (artinAction e T w g x) := by
    simp only [u, artinAction, artinOf, MonoidHom.comp_apply, padBraid_loop]
    exact insert_action (letter e) T w v y (artinLoopsOf (letter e) T w g) x
  intro z hz
  obtain ⟨x,hx⟩ := hz.exists_hasEigenvector
  apply units (w ++ v) len ⟨u.val,hu⟩ z
  change (artinAction e T (w ++ v) u).HasEigenvalue z
  refine End.hasEigenvalue_of_hasEigenvector (x := A x) ?_
  refine ⟨End.mem_eigenspace_iff.mpr ?_,fun h => hx.2 (inj (h.trans (map_zero A).symm))⟩
  rw [commute,hx.apply_eq_smul,map_smul]

variable
    (hs : Function.Involutive (HopfAlgebra.antipode k (A := J)))

include hs in
theorem pure_multiplicity (units : PureOnLong e T)
    (i : Fin n) (w : List (Fin n)) (g : DiskBraids.colored w)
    (hg : g ∈ DiskBraids.pure (DiskBraids.colored w)) : UnitEigen (postcompositionAction e T i w g) := by
  intro z hz
  obtain ⟨x,hx⟩ := hz.exists_hasEigenvector
  let B := multiplicityToInvariants e hs i w
  apply pure_on_any e T units (w ++ [duality e hs i])
    (padBraid (letter e) T w [duality e hs i] g) (pad_pure e T _ _ _ hg) z
  refine End.hasEigenvalue_of_hasEigenvector (x := B x) ?_
  refine ⟨End.mem_eigenspace_iff.mpr ?_,fun h => hx.2 (B.injective (h.trans (map_zero B).symm))⟩
  exact (multiplicityToInvariants_action e T hs i w g x).trans ((congrArg B hx.apply_eq_smul).trans (map_smul B z x))

end LeanK6.Divisibility
