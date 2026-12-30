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

public import LeanK6.TensorNorms.Filtrations.Refinement

@[expose] public section

/-!
# Quotient norms in successive tensor refinements

A common choice of exchanges and of the Ξ refinement specifies tensor subquotients for
each branch. The quotient norms are all induced by `Tower.π`.
-/

noncomputable section
namespace LeanK6.Flag.TensorSlots.Tower
open LeanK6.Orthogonal Module Factors
open scoped TensorProduct
variable {K P B L : Type} [Field K] [Fintype P] [DecidableEq P]
    [Fintype B] [DecidableEq B] {q : Matrix B P K}
    [AddCommGroup L] [Module K L] [FiniteDimensional K L]
    {R : ℕ → Type} [∀ i, AddCommGroup (R i)] [∀ i, Module K (R i)]
    [∀ i, FiniteDimensional K (R i)]
    (E : ∀ i, R (i+1) ≃ₗ[K] R i ⊗[K] Fiber q K K)


variable {w : AddValuation K (WithTop ℝ)} [Nonempty B]
    {s : L ⊗[K] (P → K) → WithTop ℝ} {n : ℕ}
    {D F : Type} [AddCommGroup D] [Module K D] [AddCommGroup F] [Module K F]
    (a₀ : L ⊗[K] R 0 → WithTop ℝ)
section Site
open LeanK6.PartialTrace LeanK6.Flag.TensorCut
attribute [local instance] tpFinite
variable {X : Type*} {G : Aux K X P}
    {W U V : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    {β : W → WithTop ℝ} {α : (L ⊗[K] (P → K)) ⊗[K] W → WithTop ℝ}
    {c ratio : ℝ} {δ : U ⊗[K] V → WithTop ℝ} {T : Submodule K V}

set_option maxHeartbeats 620000 in
theorem build_paths (balls : ScalarBalls w) (full : Function.Surjective w)
    {g : Matrix P B K} (hg : q * g = 1)
    (hs : IsNorm w s) (hr : IsNorm w β) (ha : IsNorm w α)
    (size : (space balls full hs hr ha).rank ≤ (finrank K (L ⊗[K] R 0) : ℝ) * ratio)
    (ha₀ : IsNorm w a₀)
    (j : ∀ i, ((P → K) ⊗[K] R i) →ₗ[K] W) (inj : ∀ i < n, Function.Injective (j i))
    (e : Fin n → W →ₗ[K] W)
    (gain : ∀ i x, α x ≤ α (TensorProduct.map LinearMap.id (e i) x))
    (gain' : ∀ i x, β x ≤ β (e i x))
    (insert : ∀ i < n, Gain 0
      (level E a₀ (fun k => α ∘ TensorProduct.map LinearMap.id (j k)) i)
      (α ∘ TensorProduct.map LinearMap.id (j i)) (ins K P L (R i)))
    {top : L ⊗[K] R 0 → WithTop ℝ}
    (terminal : IsQuotient (π E L n)
      (level E a₀ (fun k => α ∘ TensorProduct.map LinearMap.id (j k)) n) top)
    (up : ℕ → L ⊗[K] R 0 → WithTop ℝ)
    (proj : TopProjection w c δ T top (up 0))
    (contracted : ∀ i : Fin n, Contraction G q w (up i.val) (up (i.val+1)))
    (finish : up n = a₀)

    (A : Slot K D (L ⊗[K] (P → K))) (C : Slot K F W)
    (J : ∀ i, Slot K F ((P → K) ⊗[K] R i))
    (hA : A.Stable (Coev.k q.mulVecLin L))
    (nat : ∀ i < n, ∀ m x, C.op m (j i x) = j i ((J i).op m x))
    (rows : Xi.Rows C (fun i : Fin n => j i.val)
      (fun i => Factors.S q (R i.val)) e) :
    ∃ M : Layer G q n c ratio (space balls full hs hr ha) (L ⊗[K] R 0),
      M.down 0 = a₀ ∧ M.down n = top ∧ M.up = up ∧
      ∀ Z, M.Branch Z → 0 < Z.rank →
        Comes balls full (sides hs hr ha A C) Z := by
  let a (i : ℕ) := α ∘ TensorProduct.map LinearMap.id (j i)
  obtain ⟨down,hzero,hq,hout⟩ := descend E a₀ a (r := fun i => β ∘ j i)
    balls full hg hs (fun i hi => hr.pullback _ (inj i hi)) ha₀
    (fun i hi => ha.pullback _ (Xi.right_injective _ (inj i hi))) insert
  have ht := (hq n le_rfl).2.unique terminal
  let L' := A
  let R' := fun i : Fin n => J i.val
  let N := fun i : Fin n => sides hs (hr.pullback (j i.val) (inj _ i.isLt))
    (ha.pullback _ (Xi.right_injective (j i.val) (inj _ i.isLt))) L' (R' i)
  let M₀ := fun i : Fin n =>
    sides hs (hr.pullback (rows.enter i) (rows.inj i))
      (ha.pullback _ (Xi.right_injective (rows.enter i) (rows.inj i))) L' (rows.D i)
  obtain ⟨rest,xi,zero,toWhole,hpart,hJ⟩ := Xi.Rows.paths
    (U := fun i : Fin n => (P → K) ⊗[K] R i.val) balls full _
    (fun i => Factors.S q (R i.val)) hs hr ha L' C hA R' (fun i => j i.val)
    (fun i => inj _ i.isLt) (fun i => nat _ i.isLt) e gain gain' rows
  let part (i : Fin n) : Xi.Parts balls full (M₀ i) (N i) := Classical.choice (hpart i)
  have changes (i : Fin n) :
      ∃ M : Exchange w (down i.val) (down (i.val+1)) ((N i).packet balls full),
      ∀ Z ∈ M.targets, Comes balls full (N i) Z := by
    have hc := Coev.matrix_conditions (L := L) (R := R i.val) hg
    exact exchange_paths balls full _ _ hs (hr.pullback _ (inj _ i.isLt))
      (ha.pullback _ (Xi.right_injective _ (inj _ i.isLt))) L' (R' i)
      hA (hJ i)
      (ins K P L (R i.val)) hc.1 hc.2
      (level_norm E a₀ a hg ha₀ (fun j hj => ha.pullback _ (Xi.right_injective _ (inj j hj)))
        i.val i.isLt.le) (insert _ i.isLt) (π E L i.val)
      (hq i.val i.isLt.le).2 (hout _ i.isLt)
  choose change follows using changes
  have hu (k) (hk : k ≤ n) : IsNorm w (up k) := by
    rcases hk.eq_or_lt with rfl|lt
    · rwa [finish]
    · exact ((contracted ⟨k,lt⟩).port balls full).1
  let M : Layer G q n c ratio (space balls full hs hr ha) (L ⊗[K] R 0) := {
    size := size
    whole := fun i => (M₀ i).packet balls full
    main := fun i => (N i).packet balls full
    other := fun i => (part i).other
    cut := fun i => (part i).cut
    residual := fun i => (part i).residual
    rest := rest
    xi := xi
    down := down
    up := up
    norm := fun k h => (hq k h).1
    actual := hu
    change := change
    projection := (show TopProjection w c δ T (down n) (up 0) from ht.symm ▸ proj).projection
    finish := finish.trans hzero.symm
    port := fun i => Classical.choice ((contracted i).port balls full).2
  }
  refine ⟨M,hzero,ht,rfl,?_⟩
  intro Z hz pos
  rcases hz with left|⟨i,right⟩
  · exact (pos.ne' (zero Z left)).elim
  · rcases Multiset.mem_add.mp right with hmain | hres
    · obtain ⟨U,hu',hU⟩ := follows i _ hmain
      exact ⟨U,((toWhole i).trans (part i).path).trans hu',hU⟩
    · obtain ⟨U,hu',hU⟩ := (part i).follow _ hres
      exact ⟨U,(toWhole i).trans hu',hU⟩

end Site
end LeanK6.Flag.TensorSlots.Tower

end
