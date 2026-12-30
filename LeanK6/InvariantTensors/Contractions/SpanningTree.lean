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

public import LeanK6.LinkInvariants.RibbonTangles.Placement

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7800

namespace LeanK6.Divisibility.TensorContractions
open LeanK6.IntegralTensors LeanK6.TracePairing LeanK6.Ribbon

section Counting
variable {V E : Type*} [Fintype V] [Fintype E] (G : Wiring V E)

/-- Greedily attach a new vertex across a cut, until the restriction of
the selected edges connects the entire graph. -/
private theorem extend_tree (h : G.Connected) (root : V)
    (S : Finset V) (B : Finset E) (hroot : root ∈ S)
    (hsize : B.card + 1 = S.card)
    (hends : ∀ e ∈ B, G.src e ∈ S ∧ G.dst e ∈ S)
    (hconnect : ∀ P : V → Prop, (∀ e ∈ B, P (G.src e) ↔ P (G.dst e)) →
      ∀ x ∈ S, P root ↔ P x) :
    ∃ T : Finset E, T.card + 1 = Fintype.card V ∧ G.Connects (· ∈ T) := by
  classical
  by_cases hf : ∀ x, x ∈ S
  · refine ⟨B, hsize.trans (by rw [show S = Finset.univ from Finset.eq_univ_of_forall hf, Finset.card_univ]), ?_⟩
    intro P hp x y
    exact (hconnect P hp x (hf x)).symm.trans (hconnect P hp y (hf y))
  have hex : ∃ e, ¬(G.src e ∈ S ↔ G.dst e ∈ S) := by
    by_contra! hall
    exact hf fun x => (h (· ∈ S) (fun e _ => hall e) root x).mp hroot
  obtain ⟨e, he⟩ := hex
  obtain ⟨x, y, hx, hy, hpair⟩ : ∃ x y, x ∈ S ∧ y ∉ S ∧
      (G.src e = x ∧ G.dst e = y ∨ G.src e = y ∧ G.dst e = x) := by
    by_cases hs : G.src e ∈ S
    · exact ⟨G.src e, G.dst e, hs, fun ht => he (iff_of_true hs ht), Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨G.dst e, G.src e, Classical.byContradiction fun ht => he (iff_of_false hs ht),
        hs, Or.inr ⟨rfl,rfl⟩⟩
  have hcard := Finset.card_insert_of_notMem hy
  apply extend_tree h root (insert y S) (insert e B) (Finset.mem_insert_of_mem hroot)
  · have hnew : e ∉ B := fun h => he (iff_of_true (hends e h).1 (hends e h).2)
    rw [hcard, Finset.card_insert_of_notMem hnew, hsize]
  · intro f hf
    rcases Finset.mem_insert.mp hf with rfl|hf
    · rcases hpair with ⟨hs,ht⟩ | ⟨hs,ht⟩ <;> simp [hs,ht,hx]
    exact ⟨Finset.mem_insert_of_mem (hends f hf).1, Finset.mem_insert_of_mem (hends f hf).2⟩
  intro P hp z hz
  have hprev := hconnect P fun f hf => hp f (Finset.mem_insert_of_mem hf)
  rcases Finset.mem_insert.mp hz with rfl | hz
  · apply (hprev x hx).trans
    have hxy := hp e (Finset.mem_insert_self ..)
    rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hxy
    exact hxy.symm
  exact hprev _ hz
termination_by Fintype.card V - S.card
decreasing_by
  classical
  have hk := Finset.card_le_univ (insert y S)
  omega

theorem spanning_tree [Nonempty V] (h : G.Connected) :
    ∃ T : Finset E, T.card + 1 = Fintype.card V ∧ G.Connects (· ∈ T) := by
  classical
  let x := Classical.arbitrary V
  apply extend_tree G h x {x} ∅ (by simp) (by simp) (by simp)
  intro P _ y hy
  rw [Finset.mem_singleton.mp hy]

/-- A loop is admissible, including a self-loop on the only vertex. -/
theorem cut_of_positive_betti [Nonempty V] (h : G.Connected)
    (hb : 1 ≤ excess V E) :
    ∃ a, G.Nonseparating a := by
  obtain ⟨T, ht, he⟩ := spanning_tree G h
  have hc : Fintype.card V ≤ Fintype.card E := by unfold excess at hb; omega
  have hlt : T.card < (Finset.univ : Finset E).card := ht.trans_le hc
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨a, fun P hp => he P ?_⟩
  intro e hmem
  exact hp e fun h' => ha (h' ▸ hmem)

/-- The first Betti number b of the connected multigraph satisfies
b + t = 1 + l.  We prove the cardinal inequality before using ℕ-subtraction. -/
theorem betti [Nonempty V] (h : G.Connected) (hout : ∀ w, G.outputs w ≤ 2) :
    excess V E + G.arityCount 0 = 1 + G.arityCount 2 := by
  obtain ⟨T,hT,-⟩ := spanning_tree G h
  have he := Finset.card_le_univ T
  have hs := G.arity_balance hout
  unfold excess
  omega

/-- For m = n + 1 cyclic sheets the count includes a nonseparating self-loop when b = 1. -/
theorem cyclic_numbers [DecidableEq E] (hb : 1 ≤ excess V E) (a : E) (n : ℕ) :
    excess (Fin (n+1) × V) (Fin (n+1) × E) = 1 + (n+1) * (excess V E - 1) ∧
    (G.cycle a n).arityCount 2 = (n+1) * G.arityCount 2 ∧
    (G.cycle a n).arityCount 0 = (n+1) * G.arityCount 0 := by
  refine ⟨?_, G.cycle_arity a n 2, G.cycle_arity a n 0⟩
  unfold excess at *
  have he : Fintype.card V ≤ Fintype.card E := by omega
  have hm := Nat.mul_le_mul_left (n+1) he
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    show Fintype.card E + 1 - Fintype.card V - 1 = Fintype.card E - Fintype.card V by omega,
    Nat.mul_sub]
  omega

end Counting

section Bound
variable {K : Type*} [Field K] [CharZero K] {N p : ℕ}
    {v : K → ℝ} {Allowed : K → Prop} {x : K}
    {V E : Type*} [Fintype V] [Fintype E] {G : Wiring V E}

/-- The first expression in (5.3), before substituting b = 1+l−t. The hypothesis is the
scalar expansion of the projected links. The zero contraction is handled by the left
disjunct of `AtLeast`. -/
theorem meridian_bound (hx : Expansion Allowed N G x)
    (hv : NormalizedAt p v) (ha : Nonarch v) (hN : N ≠ 0)
    (hJ : ∀ j, Allowed j → AtLeast v 0 j) :
    AtLeast v ((2 * (G.arityCount 2 : ℝ) - 2 * (excess V E : ℝ)) * v (N : K)) x := by
  obtain ⟨s,hs,he⟩ := hx.clear hv ha hJ
  by_cases h : x = 0
  · exact Or.inl h
  right
  have hn : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hs' : s ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at he
    exact mul_ne_zero (pow_ne_zero _ hn) h he
  have hvs := hs.resolve_left hs'
  have he' := congrArg v he
  rw [hv.mul _ _ (pow_ne_zero _ hn) h, hv.mul _ _ (pow_ne_zero _ hn) hs',
    hv.pow hn, hv.pow hn, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at he'
  linarith

/-- The complete lower bound in (5.3). -/
theorem equation_5_3 (hx : Expansion Allowed N G x)
    (hv : NormalizedAt p v) (ha : Nonarch v) (hN : N ≠ 0)
    (hJ : ∀ j, Allowed j → AtLeast v 0 j)
    (hb : excess V E + G.arityCount 0 = 1 + G.arityCount 2) :
    AtLeast v (2 * ((G.arityCount 0 : ℝ) - 1) * v (N : K)) x := by
  have he : (excess V E : ℝ) + G.arityCount 0 = 1 + G.arityCount 2 := by exact_mod_cast hb
  rw [show 2 * ((G.arityCount 0 : ℝ) - 1) =
    2 * G.arityCount 2 - 2 * excess V E by linarith]
  exact meridian_bound hx hv ha hN hJ

theorem integral_of_sink [Nonempty V] (hx : Expansion Allowed N G x)
    (hv : NormalizedAt p v) (ha : Nonarch v) (hN : N ≠ 0)
    (hJ : ∀ j, Allowed j → AtLeast v 0 j)
    (hc : G.Connected) (hout : ∀ w, G.outputs w ≤ 2) (ht : 1 ≤ G.arityCount 0) :
    AtLeast v 0 x := by
  have hN' := (integral_nat hv N).resolve_left (Nat.cast_ne_zero.mpr hN)
  have ht' : (1 : ℝ) ≤ G.arityCount 0 := by exact_mod_cast ht
  have h := equation_5_3 hx hv ha hN hJ (betti G hc hout)
  exact Or.imp_right ((mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr ht')) hN').trans ·) h

theorem cyclic_bound [Nonempty V] [DecidableEq E] (a : E) (n : ℕ)
    (hx : Expansion Allowed N (G.cycle a n) x)
    (hv : NormalizedAt p v) (ha : Nonarch v) (hN : N ≠ 0)
    (hJ : ∀ j, Allowed j → AtLeast v 0 j)
    (hc : G.Connected) (hout : ∀ w, G.outputs w ≤ 2) (hb : 1 ≤ excess V E) :
    AtLeast v (2 * (((n+1) * G.arityCount 0 : ℕ) - (1 : ℝ)) * v (N : K)) x := by
  obtain ⟨hb',hl',ht'⟩ := cyclic_numbers G hb a n
  rw [← ht']
  apply equation_5_3 hx hv ha hN hJ
  rw [hb',hl',ht',add_assoc,← Nat.mul_add]
  have he := betti G hc hout
  rw [show excess V E - 1 + G.arityCount 0 = G.arityCount 2 by omega]

variable {I : E → Type*} [DecidableEq E] [∀ e, Fintype (I e)]

/-- Cutting a nonseparating edge gives a single matrix T.  All m > 0 work
simultaneously, with all vertex factors retained in A. -/
theorem trace_powers [Nonempty V] [∀ e, DecidableEq (I e)] (A : Entries V I K)
    (hx : Expands Allowed N G A)
    (hv : NormalizedAt p v) (ha : Nonarch v) (hN : N ≠ 0)
    (hJ : ∀ j, Allowed j → AtLeast v 0 j)
    (hc : G.Connected) (hout : ∀ w, G.outputs w ≤ 2) (hb : 1 ≤ excess V E)
    {a : E} (hcut : G.Nonseparating a) :
    ∀ m : ℕ, 0 < m → AtLeast v (-(2 * v (N : K))) (Matrix.trace ((cutMatrix A a)^m)) := by
  rintro (_|n) hm
  · exact (Nat.lt_irrefl _ hm).elim
  rw [← copies_eq_power_trace A a n]
  have h := cyclic_bound a n
    (hx.rewired a n (G.cycle_connected hcut n) (hx.local_entries.copies_uses a n))
    hv ha hN hJ hc hout hb
  have hN' := (integral_nat hv N).resolve_left (Nat.cast_ne_zero.mpr hN)
  refine Or.imp_right (fun h' => le_trans ?_ h') h
  have ht : 0 ≤ (((n+1) * G.arityCount 0 : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith [mul_nonneg ht hN']

end Bound

section Powers
variable {K : Type*} [Field K] {p : ℕ} {v : K → ℝ}
    {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

open Classical in
/-- The distinct nonzero eigenvalues. -/
def nonzeroEigenvalues (g : Module.End K W) : Finset K := (modes g).erase 0

theorem mem_nonzeroEigenvalues (g : Module.End K W) (μ : K) :
    μ ∈ nonzeroEigenvalues g ↔ μ ≠ 0 ∧ g.HasEigenvalue μ := by
  classical
  rw [nonzeroEigenvalues, Finset.mem_erase, mem_modes_iff]
  apply and_congr_right
  intro _
  constructor
  · rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank]
    exact fun h => Module.End.hasEigenvalue_of_hasGenEigenvalue
      (Module.End.hasGenEigenvalue_iff.mpr h)
  · intro h hbot
    exact (Module.End.hasEigenvalue_iff.mp h)
      (bot_unique (Module.End.eigenspace_le_maxGenEigenspace.trans_eq hbot))

variable [IsAlgClosed K]

/-- The nilpotent part of each generalized eigenspace has been accounted for
in `trace_power_eq_modes`.  The zero root drops out for every positive power. -/
theorem trace_nonzero_modes (g : Module.End K W) {m : ℕ} (hm : 0 < m) :
    LinearMap.trace K W (g^m) = ∑ μ ∈ nonzeroEigenvalues g,
      (Module.finrank K (g.maxGenEigenspace μ) : K) * μ ^ m := by
  classical
  rw [trace_power_eq_modes, nonzeroEigenvalues, Finset.sum_erase]
  rw [zero_pow hm.ne', mul_zero]

variable [CharZero K]

/-- A single inverse Vandermonde matrix, indexed by the distinct nonzero roots,
is used in `weighted_power_bound` via `nat_weighted_nonnegative`. No
multiplicity need be a p-adic unit. -/
theorem eigenvalues_integral (hv : NormalizedAt p v) (ha : Nonarch v)
    (g : Module.End K W) {c : ℝ}
    (hb : ∀ m : ℕ, 0 < m → AtLeast v c (LinearMap.trace K W (g ^ m))) :
    ∀ μ, μ ≠ 0 → g.HasEigenvalue μ → 0 ≤ v μ := by
  classical
  have hpos : ∀ μ ∈ nonzeroEigenvalues g, 0 < Module.finrank K (g.maxGenEigenspace μ) :=
    fun μ h => mode_dimension_pos g μ (Finset.mem_of_mem_erase h)
  have bound (m : ℕ) (hm : 0 < m) := by
    have h := hb m hm
    rw [trace_nonzero_modes g hm] at h
    exact h
  intro μ hμ he
  have h := nat_weighted_nonnegative hv ha (nonzeroEigenvalues g) id
    (fun z => Module.finrank K (g.maxGenEigenspace z)) (fun _ _ _ _ h => h)
    hpos (c := c) bound μ ((mem_nonzeroEigenvalues g μ).mpr ⟨hμ,he⟩)
  exact h.resolve_left hμ

theorem trace_integral (hv : NormalizedAt p v) (ha : Nonarch v)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K) {c : ℝ}
    (hb : ∀ m : ℕ, 0 < m → AtLeast v c (Matrix.trace (A ^ m))) :
    AtLeast v 0 (Matrix.trace A) := by
  have he : ∀ m : ℕ, 0 < m → AtLeast v c (LinearMap.trace K _ (A.mulVecLin ^ m)) := by
    intro m hm
    rw [← Matrix.mulVecLin_pow, Matrix.trace_mulVecLin_eq]
    exact hb m hm
  have h₁ := trace_nonzero_modes A.mulVecLin (m := 1) zero_lt_one
  simp only [pow_one, Matrix.trace_mulVecLin_eq] at h₁
  rw [h₁]
  refine Finset.sum_induction _ (AtLeast v 0) (ha 0) (Or.inl rfl) ?_
  intro μ hμ
  obtain ⟨h₀,hev⟩ := (mem_nonzeroEigenvalues A.mulVecLin μ).mp hμ
  exact integral_product hv (integral_nat hv _)
    (Or.inr (eigenvalues_integral hv ha _ he μ h₀ hev))

end Powers

section Components

/-- Having a sink suffices even if there are cycles.
Otherwise b is positive, and the cut is taken outside a spanning tree. -/
theorem connected {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {V E : Type*} [Fintype V] [Fintype E] [Nonempty V] [DecidableEq E]
    {I : E → Type*} [∀ e, Fintype (I e)] {G : Wiring V E}
    {N p : ℕ} {v : K → ℝ} {Allowed : K → Prop}
    (hv : NormalizedAt p v) (ha : Nonarch v) (hN : N ≠ 0)
    (hJ : ∀ j, Allowed j → AtLeast v 0 j) (hc : G.Connected)
    (hout : ∀ w, G.outputs w ≤ 2) (A : Entries V I K)
    (hx : Expands Allowed N G A) : AtLeast v 0 (contract A) := by
  classical
  by_cases ht : 1 ≤ G.arityCount 0
  · exact integral_of_sink hx.original hv ha hN hJ hc hout ht
  have hb : 1 ≤ excess V E := by have := betti G hc hout; omega
  obtain ⟨a,hcut⟩ := cut_of_positive_betti G hc hb
  rw [contract_eq_trace A a]
  exact trace_integral hv ha _ (trace_powers A hx hv ha hN hJ hc hout hb hcut)

variable {I : Type*} {K : Type*} {d : I → ℕ} {D : Diag K d} {N : ℕ} {Allowed : K → Prop}
variable [Field K] [CharZero K] [IsAlgClosed K]
    {p : ℕ} {v : K → ℝ}

/-- Apply the connected argument to each component using the sheet and port maps of the
rewired graph. -/
theorem components (κ : Calculus D N Allowed) (hv : NormalizedAt p v)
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
    · exact connected hv ha hN hJ hc hout _ (h.expands κ hc)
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
      (components κ hv ha hN hJ hB (fun w => by rw [hb]; exact hout _))
      (components κ hv ha hN hJ hC (fun w => by rw [hd]; exact hout _))
termination_by Fintype.card V
decreasing_by
  · classical
    exact Fintype.card_subtype_lt hu
  · classical
    exact Fintype.card_subtype_lt (not_not.mpr hw)

end Components

open LeanK6.IntegralTensors.Orbit LeanK6.IntegralTensors.Permutation LeanK6.GroundField
open Numbering
variable {I J L : Type*} {d : L → ℕ} {C : I → L} {s t : J → List I} {N : ℕ}

theorem diagrams {p : ℕ} [Fact p.Prime]
    {D : Diag (PadicAlgCl p) d} {Allowed : PadicAlgCl p → Prop}
    {a : Coefficient (fun i => d (C i)) s t → PadicAlgCl p}
    (h : Vertices N D C s t a) (κ : Calculus D N Allowed)
    (hN : N ≠ 0) (hJ : ∀ x, Allowed x → AtLeast (finiteValue p) 0 x) :
    Diagrams (fun i => d (C i)) s t p a := by
  classical
  intro r j n F B i
  obtain ⟨A,hA,ho,he⟩ := h.network B i
  unfold Placement.contraction LeanK6.IntegralTensors.Orbit.copies
  rw [he]
  exact components κ (finiteValue_normalized p) (finiteValue_nonarch p) hN hJ hA ho

end LeanK6.Divisibility.TensorContractions
