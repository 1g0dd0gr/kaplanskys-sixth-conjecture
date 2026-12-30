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

public import LeanK6.InvariantTensors.Contractions.Moments

@[expose] public section

/-!
# Contraction multigraphs (§5.2)

Finite edge types allow loops and parallel edges. Connectedness is expressed by the
absence of a nontrivial cut. We choose a nonseparating edge and prove connectedness
after cyclic resuturing of any positive number of copies.
-/

namespace LeanK6.IntegralTensors

structure Wiring (V E : Type*) where
  src : E → V
  dst : E → V

namespace Wiring
variable {V E : Type*} (G : Wiring V E)

def Connects (R : E → Prop) : Prop :=
  ∀ P : V → Prop, (∀ e, R e → (P (G.src e) ↔ P (G.dst e))) →
    ∀ x y, P x ↔ P y

def Connected : Prop := G.Connects (fun _ => True)

def Nonseparating (a : E) : Prop := G.Connects (· ≠ a)

section Finite
variable [Fintype V] [Fintype E]

/-- Greedily attach a new vertex across a cut, until the restriction of
the selected edges connects the entire graph. -/
private theorem extend_selection (h : G.Connected) (root : V)
    (S : Finset V) (B : Finset E) (hroot : root ∈ S)
    (hsize : B.card + 1 ≤ S.card)
    (hconnect : ∀ P : V → Prop, (∀ e ∈ B, P (G.src e) ↔ P (G.dst e)) →
      ∀ x ∈ S, P root ↔ P x) :
    ∃ T : Finset E, T.card + 1 ≤ Fintype.card V ∧ G.Connects (· ∈ T) := by
  classical
  by_cases hf : ∀ x, x ∈ S
  · refine ⟨B, hsize.trans (Finset.card_le_univ _), ?_⟩
    intro P hp x y
    exact (hconnect P hp x (hf x)).symm.trans (hconnect P hp y (hf y))
  have hex : ∃ e, ¬(G.src e ∈ S ↔ G.dst e ∈ S) := by
    by_contra! hall
    exact hf fun x => (h (· ∈ S) (fun e _ => hall e) root x).mp hroot
  obtain ⟨e, he⟩ := hex
  obtain ⟨x, y, hx, hy, hdir⟩ : ∃ x y, x ∈ S ∧ y ∉ S ∧
      ∀ P : V → Prop, (P (G.src e) ↔ P (G.dst e)) → (P x ↔ P y) := by
    by_cases hs : G.src e ∈ S
    · exact ⟨G.src e, G.dst e, hs, fun ht => he (iff_of_true hs ht), fun _ a => a⟩
    · exact ⟨G.dst e, G.src e, Classical.byContradiction fun ht => he (iff_of_false hs ht),
        hs, fun _ a => a.symm⟩
  have hcard := Finset.card_insert_of_notMem hy
  apply extend_selection h root (insert y S) (insert e B) (Finset.mem_insert_of_mem hroot)
  · rw [hcard]
    exact Nat.add_le_add_right ((Finset.card_insert_le _ _).trans hsize) 1
  intro P hp z hz
  have hprev := hconnect P fun f hf => hp f (Finset.mem_insert_of_mem hf)
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact (hprev x hx).trans (hdir P (hp _ (Finset.mem_insert_self ..)))
  exact hprev _ hz
termination_by Fintype.card V - S.card
decreasing_by
  classical
  have hk := Finset.card_le_univ (insert y S)
  omega

theorem small_connected [Nonempty V] (h : G.Connected) :
    ∃ T : Finset E, T.card + 1 ≤ Fintype.card V ∧ G.Connects (· ∈ T) := by
  classical
  let x := Classical.arbitrary V
  apply G.extend_selection h x {x} ∅ (by simp) (by simp)
  intro P _ y hy
  rw [Finset.mem_singleton.mp hy]

/-- A loop is admissible, including a self-loop on the only vertex. -/
theorem has_nonseparating [Nonempty V] (h : G.Connected)
    (hc : Fintype.card V ≤ Fintype.card E) :
    ∃ a, G.Nonseparating a := by
  obtain ⟨T, ht, he⟩ := G.small_connected h
  have hlt : T.card < (Finset.univ : Finset E).card := ht.trans hc
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨a, fun P hp => he P ?_⟩
  intro e hmem
  exact hp e fun h' => ha (h' ▸ hmem)

/-- Output multiplicity counts all occurrences. -/
noncomputable def outputs (x : V) : ℕ :=
  open Classical in ∑ e, if G.src e = x then 1 else 0

noncomputable def arityCount (a : ℕ) : ℕ :=
  ∑ x, if G.outputs x = a then 1 else 0

theorem arity_balance (h : ∀ x, G.outputs x ≤ 2) :
    Fintype.card E + G.arityCount 0 = Fintype.card V + G.arityCount 2 := by
  classical
  have hsum : ∑ x, G.outputs x = Fintype.card E := by
    simp only [outputs]
    rw [Finset.sum_comm]
    simp
  have hpoint : ∀ x, G.outputs x + (if G.outputs x = 0 then 1 else 0) =
      1 + (if G.outputs x = 2 then 1 else 0) := by
    intro x
    have := h x
    split_ifs <;> omega
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => hpoint x)
  simp only [Finset.sum_add_distrib, hsum, Finset.sum_const,
    Finset.card_univ, smul_eq_mul,mul_one] at he
  simpa only [arityCount] using he

end Finite

def advance {k : ℕ} (i : Fin (k+1)) : Fin (k+1) := Fin.lastCases 0 (fun j => j.succ) i

@[simp] theorem advance_step {k : ℕ} (j : Fin k) : advance j.castSucc = j.succ := by
  simp [advance]

@[simp] theorem advance_last (k : ℕ) : advance (Fin.last k) = 0 := by
  simp [advance]

def retreat {k : ℕ} (i : Fin (k+1)) : Fin (k+1) := Fin.cases (Fin.last k) (fun j => j.castSucc) i

@[simp] theorem retreat_advance {k : ℕ} (i : Fin (k+1)) : retreat (advance i) = i := by
  induction i using Fin.lastCases with
  | last => simp [retreat]
  | cast j => simp [retreat]

/-- Each marked output goes to the preceding sheet's marked input. -/
def cycle [DecidableEq E] (a : E) (k : ℕ) :
    Wiring (Fin (k+1) × V) (Fin (k+1) × E) :=
  ⟨fun z => (z.1, G.src z.2),
   fun z => (if z.2 = a then retreat z.1 else z.1, G.dst z.2)⟩

theorem cycle_connected [DecidableEq E] {a : E} (ha : G.Nonseparating a) (k : ℕ) :
    (G.cycle a k).Connected := by
  intro P hp
  have hsheet (i : Fin (k+1)) (x y : V) : P (i,x) ↔ P (i,y) := by
    apply ha (fun v => P (i,v)) _ x y
    intro e he
    simpa only [cycle, ite_eq_right he] using hp (i,e) trivial
  have hstep (i : Fin (k+1)) : P (i, G.dst a) ↔ P (advance i, G.src a) := by
    simpa only [cycle, ite_true, retreat_advance] using (hp (advance i,a) trivial).symm
  have hroot (i : Fin (k+1)) : P (0,G.src a) ↔ P (i,G.src a) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have hs := hstep i.castSucc
      rw [advance_step] at hs
      exact ih.trans ((hsheet _ _ _).trans hs)
  rintro ⟨i,x⟩ ⟨j,y⟩
  exact ((hroot i).trans (hsheet i _ x)).symm.trans ((hroot j).trans (hsheet j _ y))

theorem cycle_outputs [Fintype E] [DecidableEq E] (a : E) (k : ℕ)
    (i : Fin (k+1)) (x : V) : (G.cycle a k).outputs (i,x) = G.outputs x := by
  classical
  simp only [outputs, cycle, Fintype.sum_prod_type, Prod.mk.injEq]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem cycle_arity [Fintype E] [Fintype V] [DecidableEq E] (a : E) (k j : ℕ) :
    (G.cycle a k).arityCount j = (k+1) * G.arityCount j := by
  simp only [arityCount, Fintype.sum_prod_type, cycle_outputs]
  simp

end Wiring
end LeanK6.IntegralTensors
