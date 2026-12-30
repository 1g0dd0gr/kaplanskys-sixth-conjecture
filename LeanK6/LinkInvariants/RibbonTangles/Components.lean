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

public import LeanK6.LinkInvariants.RibbonTangles.Cycles

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Splitting into connected components (§5.2) -/

noncomputable section
namespace LeanK6.Ribbon
open LeanK6.IntegralTensors LeanK6.IntegralTensors.Orbit


open LeanK6.TracePairing

variable {I : Type*} {K : Type*} {V E : Type}
    {d : I → ℕ} {c : E → I} {G : Wiring V E}
    {D : Diag K d} {A : Entries V (Index d c) K}
    {N : ℕ} {Allowed : K → Prop}

theorem Ends.count [Fintype E] {w : V} {l : List E}
    (h : Ends G.src {w} [] l) : G.outputs w = l.length := by
  classical
  have hset : (Finset.univ.filter (fun e => G.src e = w)) = l.toFinset := by
    ext e
    simp [h.mem]
  rw [Wiring.outputs,← Finset.card_filter,hset,List.toFinset_card_of_nodup h.nodup]

def side (G : Wiring V E) (P : V → Prop) (h : ∀ e, P (G.src e) ↔ P (G.dst e)) :
    Wiring {w // P w} {e // P (G.src e)} :=
  ⟨fun e => ⟨G.src e.val,e.property⟩,fun e => ⟨G.dst e.val,(h e.val).mp e.property⟩⟩

private theorem restrict_ends {f : E → V} {P : V → Prop} {Q : E → Prop}
    (g : {e // Q e} → {w // P w}) (hg : ∀ e, (g e).val = f e.val)
    {w : {v // P v}} {l : List E} (hu : Ends f {w.val} [] l)
    (h : ∀ e ∈ l, Q e) : Ends g {w} [] (l.attachWith Q h) := by
  constructor
  · apply (List.nodup_map_iff (Subtype.val_injective (p := Q))).mp
    rw [List.attachWith_map_subtype_val]
    exact hu.nodup
  · intro e
    simp only [List.mem_attachWith,hu.mem,Finset.mem_singleton]
    rw [← hg,Subtype.val_inj]
    simp

namespace Network

/-- Each vertex on one side of a cut still has exactly the same ports.
Their order in the tensor product is unchanged. -/
theorem restrict [Fintype E] (ha : Network G D c A)
    (P : V → Prop) [DecidablePred P] (h : ∀ e, P (G.src e) ↔ P (G.dst e)) :
    ∃ B : Entries {w // P w} (Index d (fun e : {a // P (G.src a)} => c e.val)) K,
      Network (side G P h) D (fun e => c e.val) B ∧
      (∀ w, (side G P h).outputs w = G.outputs w.val) ∧
      ∀ w x y, A w.val x y = B w (fun e => x e.val) (fun e => y e.val) := by
  classical
  let Q : E → Prop := fun e => P (G.src e)
  have each (w : {w // P w}) : ∃ B : Chart K d (fun e : {a // Q a} => c e.val),
      Piece (side G P h) D (fun e => c e.val) {w} [] B ∧
      (side G P h).outputs w = G.outputs w.val ∧
      ∀ x y, A w.val x y = B (fun e => x e.val) (fun e => y e.val) := by
    obtain ⟨u,v,hu,hv,hw⟩ := ha w.val
    have hi : ∀ e ∈ u, Q e := by
      intro e he
      apply (h e).mpr
      rw [Finset.mem_singleton.mp ((hu.mem e).mp he).1]
      exact w.property
    have ho : ∀ e ∈ v, Q e := by
      intro e he
      unfold Q
      rw [Finset.mem_singleton.mp ((hv.mem e).mp he).1]
      exact w.property
    have h₁ := restrict_ends (side G P h).dst (fun e => rfl) (w := w) hu hi
    have h₂ := restrict_ends (side G P h).src (fun e => rfl) (w := w) hv ho
    have hw' : Shows D c ((u.attachWith Q hi).map Subtype.val)
        ((v.attachWith Q ho).map Subtype.val) (A w.val) := by
      rwa [List.attachWith_map_subtype_val,List.attachWith_map_subtype_val]
    obtain ⟨B,hB,hval⟩ := hw'.restrict Subtype.val
    refine ⟨B,⟨_,_,h₁,h₂,hB⟩,?_,hval⟩
    rw [h₂.count,hv.count,List.length_attachWith]
  choose B hB hdeg he using each
  exact ⟨B,hB,hdeg,he⟩

variable [Field K] [Fintype V] [Fintype E]

private theorem on_sides [DecidableEq E] (P : V → Prop) [DecidablePred P]
    (Q : E → Prop) [DecidablePred Q] (β : E → Type) [∀ e, Fintype (β e)]
    (a : V → (∀ e, β e) → K)
    (b : {w // P w} → (∀ e : {u // Q u}, β e.val) → K)
    (c : {w // ¬P w} → (∀ e : {u // ¬Q u}, β e.val) → K)
    (hb : ∀ (w : {v // P v}) (x : ∀ e, β e), a w.val x = b w (fun e => x e.val))
    (hc : ∀ (w : {v // ¬P v}) (x : ∀ e, β e), a w.val x = c w (fun e => x e.val)) :
    (∑ x, ∏ w, a w x) = (∑ y, ∏ w, b w y) * ∑ z, ∏ w, c w z := by
  let f := Equiv.piEquivPiSubtypeProd Q β
  let L (y : ∀ e : {u // Q u}, β e.val) := ∏ w, b w y
  let R (z : ∀ e : {u // ¬Q u}, β e.val) := ∏ w, c w z
  calc
    _ = ∑ x, L (f x).1 * R (f x).2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Fintype.prod_subtype_mul_prod_subtype P]
      exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun w _ => hb w x)
        (Finset.prod_congr rfl fun w _ => hc w x)
    _ = ∑ z : (∀ e : {u // Q u}, β e.val) × (∀ e : {u // ¬Q u}, β e.val),
          L z.1 * R z.2 := f.sum_comp (fun z => L z.1 * R z.2)
    _ = _ := by rw [Fintype.sum_prod_type,Finset.sum_mul_sum]

/-- The product decomposition uses the same edge index type on both
ends, even when a multiplicity space is zero. -/
theorem split [DecidableEq E] (ha : Network G D c A) (N : ℕ) (P : V → Prop) [DecidablePred P]
    (h : ∀ e, P (G.src e) ↔ P (G.dst e)) :
    ∃ (B : Entries {w // P w} (Index d (fun e : {a // P (G.src a)} => c e.val)) K)
      (C : Entries {w // ¬P w} (Index d (fun e : {a // ¬P (G.src a)} => c e.val)) K),
      Network (side G P h) D (fun e => c e.val) B ∧
      Network (side G (fun w => ¬P w) (fun e => not_congr (h e))) D (fun e => c e.val) C ∧
      (∀ w, (side G P h).outputs w = G.outputs w.val) ∧
      (∀ w, (side G (fun w => ¬P w) (fun e => not_congr (h e))).outputs w =
        G.outputs w.val) ∧
      contract (weighted N G A) =
        contract (weighted N (side G P h) B) *
        contract (weighted N (side G (fun w => ¬P w) (fun e => not_congr (h e))) C) := by
  classical
  obtain ⟨B,hB,db,eb⟩ := ha.restrict P h
  obtain ⟨C,hC,dc,ec⟩ := ha.restrict (fun w => ¬P w) (fun e => not_congr (h e))
  refine ⟨B,C,hB,hC,db,dc,?_⟩
  refine on_sides P (fun e => P (G.src e)) (Index d c)
    (fun w x => weighted N G A w x x)
    (fun w x => weighted N (side G P h) B w x x)
    (fun w x => weighted N (side G (fun v => ¬P v) (fun e => not_congr (h e))) C w x x) ?_ ?_
  · intro w x
    simp only [weighted,db,eb]
  · intro w x
    simp only [weighted,dc,ec]

end Network

variable [Field K] [CharZero K] [IsAlgClosed K]
    {p : ℕ} {v : K → ℝ}

/-- Apply the connected argument to each component using the sheet and port maps of the
rewired graph. -/
theorem complete (κ : Calculus D N Allowed) (hv : NormalizedAt p v)
    (ha : Nonarch v) (hN : N ≠ 0) (hJ : ∀ y, Allowed y → AtLeast v 0 y)
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Wiring V E} {c : E → I} {A : Entries V (Index d c) K}
    (h : Network G D c A) (hout : ∀ w, G.outputs w ≤ 2) :
    AtLeast v 0 (contract (weighted N G A)) := by
  classical
  cases isEmpty_or_nonempty V with
  | inl hV =>
    let : IsEmpty E := ⟨fun e => hV.false (G.src e)⟩
    simpa [contract] using (integral_nat hv 1)
  | inr hw =>
    by_cases hc : G.Connected
    · exact connected_integral hv ha hN hJ hc hout _ (h.expands κ hc)
    unfold Wiring.Connected Wiring.Connects at hc
    obtain ⟨P,hc⟩ := not_forall.mp hc
    obtain ⟨hP,hc⟩ := not_forall.mp hc
    obtain ⟨x,hc⟩ := not_forall.mp hc
    obtain ⟨y,hxy⟩ := not_forall.mp hc
    obtain ⟨w,hw⟩ : ∃ w, P w := by
      by_contra! he
      exact hxy (iff_of_false (he x) (he y))
    obtain ⟨u,hu⟩ : ∃ u, ¬P u := by
      by_contra! he
      exact hxy (iff_of_true (he x) (he y))
    obtain ⟨B,C,hB,hC,hb,hd,he⟩ := h.split N P (fun e => hP e trivial)
    rw [he]
    exact integral_product hv
      (complete κ hv ha hN hJ hB (fun w => by rw [hb]; exact hout _))
      (complete κ hv ha hN hJ hC (fun w => by rw [hd]; exact hout _))
termination_by Fintype.card V
decreasing_by
  · classical
    exact Fintype.card_subtype_lt hu
  · classical
    exact Fintype.card_subtype_lt (not_not.mpr hw)

end LeanK6.Ribbon
