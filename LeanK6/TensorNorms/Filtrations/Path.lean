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

public import LeanK6.TensorNorms.Filtrations.Cuts

@[expose] public section

/-!
# Choosing a flag and lifting a scalar endomorphism

At each step, carry the larger determinant value on the changed
component. The gain in the weighted mean is the sum of the angles
divided by the dimension at the start of this step. Choose the next
nonzero branch forward. Summing these gains gives the bound for one
step with a common history for all j, as in §6.2.
-/

noncomputable section
namespace LeanK6.Flag.TensorSlots
open LeanK6.Orthogonal LeanK6.PartialTrace Module
variable {K : Type} [Field K] {w : AddValuation K (WithTop ℝ)}
    {Y : Type} [AddCommGroup Y] [Module K Y]
    {C R c b δ : ℝ} {n m : ℕ}
    {root : Packet w} {old new : Y → WithTop ℝ}

/-- Sum a scalar over a collection of cells, counting multiplicity. -/
def total (f : Packet w → ℝ) : Multiset (Packet w) →+ ℝ where
  toFun L := (L.map f).sum
  map_zero' := by simp
  map_add' _ _ := by rw [Multiset.map_add, Multiset.sum_add]

private theorem total_mass_le (L : Multiset (Packet w))
    (h : ∀ A ∈ L, 0 < A.rank → A.score ≤ b) :
    total Packet.mass L ≤ total Packet.rank L * b := by
  change (L.map Packet.mass).sum ≤ (L.map Packet.rank).sum * b
  induction L using Multiset.induction_on with
  | empty => simp
  | cons A L ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, add_mul]
    apply add_le_add _ (ih (fun X hX => h _ (Multiset.mem_cons_of_mem hX)))
    rw [← A.weighted]
    rcases A.rank_nonneg.eq_or_lt with h₀ | hp
    · rw [← h₀, zero_mul, zero_mul]
    exact mul_le_mul_of_nonneg_left (h _ (Multiset.mem_cons_self _ _) hp) hp.le

/-- A positive-dimensional summand attains at least the weighted mean. -/
theorem above_mean (L : Multiset (Packet w)) (hpos : 0 < total Packet.rank L) :
    ∃ A ∈ L, 0 < A.rank ∧ total Packet.mass L / total Packet.rank L ≤ A.score := by
  classical
  have ex : ∃ A ∈ L, 0 < A.rank := by
    change 0 < (L.map Packet.rank).sum at hpos
    induction L using Multiset.induction_on with
    | empty => simp at hpos
    | cons A L ih =>
      by_cases hp : 0 < A.rank
      · exact ⟨A, Multiset.mem_cons_self .., hp⟩
      have h₀ := le_antisymm (le_of_not_gt hp) A.rank_nonneg
      rw [Multiset.map_cons, Multiset.sum_cons, h₀, zero_add] at hpos
      obtain ⟨B,hB,hk⟩ := ih hpos
      exact ⟨B, Multiset.mem_cons_of_mem hB, hk⟩
  let S := L.toFinset.filter (fun A => 0 < A.rank)
  have mem (A) : A ∈ S ↔ A ∈ L ∧ 0 < A.rank := by simp [S]
  obtain ⟨P,hP,hk⟩ := ex
  obtain ⟨A,hA,hmax⟩ := Finset.exists_max_image S Packet.score ⟨P,(mem P).mpr ⟨hP,hk⟩⟩
  obtain ⟨hL,hposA⟩ := (mem A).mp hA
  refine ⟨A,hL,hposA,(div_le_iff₀ hpos).mpr ?_⟩
  rw [mul_comm]
  exact total_mass_le L (fun U hu hr => hmax U ((mem U).mpr ⟨hu,hr⟩))

namespace Swap
variable (E : Swap w root)

def targets : Multiset (Packet w) :=
  ({E.both} + {E.replacement}) + ({E.oldQ} + {E.outside})

theorem inherit_close (h : root.Close C) : ∀ A ∈ E.targets, A.Close C := by
  intro A hA
  simp only [targets,Multiset.mem_add,Multiset.mem_singleton] at hA
  rcases hA with (rfl | rfl) | (rfl | rfl)
  · exact E.first.close h _ (by simp)
  · exact E.second.close h _ (by simp)
  · exact E.first.close h _ (by simp)
  · exact E.first.close h _ (by simp)

theorem larger :
    E.original.mass ≤ E.replacement.mass ∧ E.newQ.mass ≤ E.oldQ.mass := by
  have h := sub_nonneg.mpr E.increase
  exact ⟨sub_nonneg.mp h, sub_nonpos.mp (E.opposite.trans_le (neg_nonpos.mpr h))⟩

/-- The gain retained on the changed component. -/
def theta : ℝ := E.replacement.mass - E.original.mass

theorem totals (balls : ScalarBalls w) (full : Function.Surjective w) :
    total Packet.rank E.targets = root.rank ∧
    total Packet.mass E.targets = root.mass + E.theta := by
  obtain ⟨hr,hm⟩ := E.first.sum balls full
  change (E.targets.map Packet.rank).sum = root.rank ∧
    (E.targets.map Packet.mass).sum = root.mass + (E.replacement.mass - E.original.mass)
  simp only [targets, Multiset.map_add, Multiset.sum_add,
    Multiset.map_singleton, Multiset.sum_singleton]
    at hr hm ⊢
  exact ⟨by rw [← E.aligned.rank_eq,hr], by linarith only [hm]⟩

end Swap

variable {X : Type*} {P B : Type} [Fintype P] [Fintype B] [DecidableEq B]
    {G : Aux K X P} {q : Matrix B P K}
    {i : Matrix P B K}
    [FiniteDimensional K Y]

/-- The full Ξ refinement at one site, both orders on the distinguished summands and the
comparisons on the common exterior Y. -/
structure Layer (G : Aux K X P) (q : Matrix B P K)
    (n : ℕ) (c R : ℝ) (root : Packet w)
    (Y : Type) [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y] where
  size : root.rank ≤ (finrank K Y : ℝ) * R
  whole : Fin n → Packet w
  main : Fin n → Packet w
  other : Fin n → Packet w
  rest : Multiset (Packet w)
  xi : Packet.Refines root (Finset.univ.val.map whole + rest)
  cut : ∀ j, Packet.Cut (whole j) (main j) (other j)
  residual : ∀ j, Swap w (other j)
  down : ℕ → Y → WithTop ℝ
  up : ℕ → Y → WithTop ℝ
  norm : ∀ j ≤ n, IsNorm w (down j)
  actual : ∀ j ≤ n, IsNorm w (up j)
  change : ∀ j : Fin n, Exchange w (down j.val) (down (j.val+1)) (main j)
  projection : Projectable w c (down n) (up 0)
  finish : up n = down 0
  port : ∀ j : Fin n, Port G q (up j.val) (up (j.val+1))

namespace Layer
variable (D : Layer G q n c R root Y)

/-- The two-order choices for both Tʲ and Xʲ/Tʲ. -/
def group (j : Fin n) : Multiset (Packet w) :=
  (D.change j).targets + (D.residual j).targets

def Branch (A : Packet w) : Prop := A ∈ D.rest ∨ ∃ j, A ∈ D.group j

omit [Fintype B] [DecidableEq B] in
theorem inherit_close (h : root.Close C) (A : Packet w) (ha : D.Branch A) :
    A.Close C := by
  rcases ha with hA|⟨j,hj⟩
  · exact D.xi.close h A (Multiset.mem_add.mpr (.inr hA))
  · have hx : D.whole j ∈ Finset.univ.val.map D.whole + D.rest :=
      Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨j,by simp,rfl⟩))
    obtain ⟨h₁,h₂⟩ := (D.cut j).close (D.xi.close h _ hx)
    rcases Multiset.mem_add.mp hj with hm|hr
    · exact (D.change j).inherit_close h₁ A hm
    · exact (D.residual j).inherit_close h₂ A hr

omit [Fintype B] [DecidableEq B] in
theorem group_rank (balls : ScalarBalls w) (full : Function.Surjective w) (j : Fin n) :
    total Packet.rank (D.group j) = (D.whole j).rank := by
  rw [group,map_add,((D.change j).totals balls full).1,
    ((D.residual j).totals balls full).1,(D.cut j).rank_eq balls full]

omit [Fintype B] [DecidableEq B] in
theorem group_gain (balls : ScalarBalls w) (full : Function.Surjective w) (j : Fin n) :
    (D.whole j).mass + (D.change j).theta ≤ total Packet.mass (D.group j) := by
  rw [group,map_add,((D.change j).totals balls full).2,
    ((D.residual j).totals balls full).2,(D.cut j).mass_eq balls full,add_right_comm]
  exact add_le_add le_rfl (le_add_of_nonneg_right (sub_nonneg.mpr (D.residual j).increase))

def cells : Multiset (Packet w) := (∑ j, D.group j) + D.rest

def totalTheta : ℝ := ∑ j, (D.change j).theta

/-- Dividing by the dimension *before* this step incorporates the
dimension weights of the distinguished summands. -/
def meanGain : ℝ := D.totalTheta / root.rank

omit [Fintype B] [DecidableEq B] in
theorem choose (balls : ScalarBalls w) (full : Function.Surjective w)
    (hp : 0 < root.rank) :
    ∃ A, D.Branch A ∧ 0 < A.rank ∧ root.score + D.meanGain ≤ A.score := by
  obtain ⟨hr,hm⟩ := D.xi.sum balls full
  simp only [Multiset.map_add,Multiset.sum_add,Multiset.map_map] at hr hm
  change (∑ j, (D.whole j).rank) + total Packet.rank D.rest = _ at hr
  change (∑ j, (D.whole j).mass) + total Packet.mass D.rest = _ at hm
  have h₁ : total Packet.rank D.cells = root.rank := by
    rw [cells,map_add,map_sum]
    simp_rw [D.group_rank balls full]
    exact hr
  have h₂ : root.mass + D.totalTheta ≤ total Packet.mass D.cells := by
    rw [cells,map_add,map_sum,← hm,add_right_comm,totalTheta,← Finset.sum_add_distrib]
    exact add_le_add (Finset.sum_le_sum fun j _ => D.group_gain balls full j) le_rfl
  obtain ⟨A,hA,hpos,havg⟩ := above_mean D.cells (h₁.symm ▸ hp)
  refine ⟨A,?_,hpos,?_⟩
  · simpa only [cells,Multiset.mem_add,Multiset.mem_sum,Finset.mem_univ,true_and,
      Branch,or_comm] using hA
  rw [h₁] at havg
  exact (add_div _ _ _).symm.le.trans
    ((div_le_div_of_nonneg_right h₂ hp.le).trans havg)

omit [Fintype B] [DecidableEq B] in
theorem gain_nonneg (balls : ScalarBalls w) (full : Function.Surjective w) :
    0 ≤ D.meanGain :=
  div_nonneg (Finset.sum_nonneg fun j _ => (D.change j).charged.nonneg balls full)
    root.rank_nonneg

omit [Fintype B] [DecidableEq B] in
/-- Push every insertion to the same exterior quotient and telescope. -/
theorem loss (balls : ScalarBalls w) (full : Function.Surjective w) :
    volume w (D.down 0) - volume w (D.down n) ≤ D.totalTheta := by
  have he := Finset.sum_le_sum (s := Finset.univ) (fun j : Fin n => fun _ =>
    (D.change j).charged.bound (D.norm _ j.isLt.le) (D.norm _ j.isLt) balls full)
  have tel : (∑ j : Fin n, (volume w (D.down j.val) - volume w (D.down (j.val+1)))) =
      volume w (D.down 0) - volume w (D.down n) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => volume w (D.down k) - volume w (D.down (k+1)))]
    simpa only [neg_sub,← Finset.sum_neg_distrib] using congrArg Neg.neg
      (Finset.sum_range_sub (fun k => volume w (D.down k)) n)
  rw [tel] at he
  exact he

/-- The projection occurs once, followed by the n contractions. -/
theorem contract_gain (hi : q * i = 1) (bad : Fails G q δ) :
    Gain (K := K) ((n : ℝ)*δ - c) (D.down n) (D.down 0) LinearMap.id := by
  have chain (k : ℕ) (hk : k ≤ n) :
      Gain (K := K) ((k : ℝ)*δ - c) (D.down n) (D.up k) LinearMap.id := by
    induction k with
    | zero =>
      rw [Nat.cast_zero,zero_mul,zero_sub]
      exact D.projection.gain
    | succ k ih =>
      have step := (D.port ⟨k,hk⟩).gain_of_failure hi (D.actual _ hk) bad
      have e : ((k+1 : ℕ) : ℝ)*δ - c = δ + ((k : ℝ)*δ - c) := by
        rw [Nat.cast_succ,add_mul,one_mul]
        ring
      intro y
      rw [e,WithTop.coe_add,add_assoc]
      exact (add_le_add le_rfl (ih (Nat.le_of_succ_le hk) y)).trans (step y)
  rw [← D.finish]
  exact chain n le_rfl

theorem comparison (balls : ScalarBalls w) (full : Function.Surjective w)
    (hi : q * i = 1) (bad : Fails G q δ) (hp : 0 < root.rank) :
    (n : ℝ)*δ - c ≤ R * D.meanGain := by
  have hY : 0 < (finrank K Y : ℝ) := by
    by_contra! h
    have hz := le_antisymm h (Nat.cast_nonneg _)
    have ht := D.size
    rw [hz,zero_mul] at ht
    exact hp.not_ge ht
  apply le_of_mul_le_mul_left _ hY
  calc
    _ ≤ volume w (D.down 0) - volume w (D.down n) :=
      volume_shift balls full (D.norm 0 (Nat.zero_le _)) (D.norm n le_rfl)
        _ (D.contract_gain hi bad)
    _ ≤ D.totalTheta := D.loss balls full
    _ = root.rank * D.meanGain := (mul_div_cancel₀ _ hp.ne').symm
    _ ≤ ((finrank K Y : ℝ) * R) * D.meanGain :=
      mul_le_mul_of_nonneg_right D.size (D.gain_nonneg balls full)
    _ = _ := mul_assoc ..

end Layer

/-- Only positive-rank branches need to refine, and the exterior type
and dimension may change at every site. -/
inductive Walk (G : Aux K X P) (q : Matrix B P K) (w : AddValuation K (WithTop ℝ))
    (n : ℕ) (c R : ℝ) : ℕ → Packet w → Prop
  | endPath (A : Packet w) : Walk G q w n c R 0 A
  | next {m : ℕ} {A : Packet w} {Z : Type}
      [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z] (D : Layer G q n c R A Z)
      (follow : ∀ U, D.Branch U → 0 < U.rank → Walk G q w n c R m U) :
      Walk G q w n c R (m+1) A

/-- The exterior vector space can change at each step of the path. -/
structure Encounter (G : Aux K X P) (q : Matrix B P K)
    (w : AddValuation K (WithTop ℝ)) (n : ℕ) (c R : ℝ) where
  A : Packet w
  pos : 0 < A.rank
  Z : Type
  [add : AddCommGroup Z]
  [mod : Module K Z]
  [finite : FiniteDimensional K Z]
  layer : Layer G q n c R A Z

attribute [instance] Encounter.add Encounter.mod Encounter.finite

omit [Fintype B] [DecidableEq B] in
/-- Choose forward, always using a branch that attains the new mean.
The entries of the resulting list retain the full layer for each
chosen history, including all the distinguished summands. -/
theorem Walk.path (balls : ScalarBalls w) (full : Function.Surjective w)
    (hC : 0 ≤ C) (hp : 0 < root.rank) (hclose : root.Close C)
    (h : Walk G q w n c R m root) :
    ∃ path : Fin m → Encounter G q w n c R,
      root.score + (∑ i, (path i).layer.meanGain) ≤ C := by
  induction m generalizing root with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simpa using (hclose.score_bound balls full hC).2
  | succ m ih =>
    cases h with
    | @next _ _ Z _ _ _ D follow =>
      obtain ⟨A,hA,hpos,havg⟩ := D.choose balls full hp
      obtain ⟨tail,ht⟩ := ih hpos (D.inherit_close hclose A hA) (follow A hA hpos)
      let head : Encounter G q w n c R := { A := root, pos := hp, Z := Z, layer := D }
      let path : Fin (m+1) → Encounter G q w n c R := Fin.cons head tail
      refine ⟨path, ?_⟩
      simp only [Fin.sum_univ_succ,path]
      rw [← add_assoc]
      exact (add_le_add havg le_rfl).trans ht

omit [Fintype B] [DecidableEq B] in
/-- One step realizes the flag bound with a single preceding history
for the summands indexed by all j. -/
theorem Walk.select (balls : ScalarBalls w) (full : Function.Surjective w)
    (hC : 0 ≤ C) (hm : 0 < m) (hp : 0 < root.rank) (hclose : root.Close C)
    (h : Walk G q w n c R m root) :
    ∃ E : Encounter G q w n c R, (m : ℝ) * E.layer.meanGain ≤ 2*C := by
  obtain ⟨path,ht⟩ := h.path balls full hC hp hclose
  have hsum : (∑ j, (path j).layer.meanGain) ≤ 2*C := by
    linarith only [ht,(hclose.score_bound balls full hC).1]
  by_contra! bad
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩, Finset.mem_univ _⟩
  have hlt := Finset.sum_lt_sum_of_nonempty hne (fun j _ => bad (path j))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum] at hlt
  exact hlt.not_ge (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))

structure Trials (G : Aux K X P) (q : Matrix B P K) (w : AddValuation K (WithTop ℝ)) where
  c : ℝ
  C : ℝ
  nonneg : 0 ≤ C
  R : ℕ → ℝ
  positive : ∀ n, 0 < n → 0 < R n
  build : ∀ n m : ℕ, 0 < n → 0 < m → ∃ A : Packet w,
    0 < A.rank ∧ A.Close C ∧ Walk G q w n c (R n) m A

theorem Trials.scalar_lifts (T : Trials G q w)
    (balls : ScalarBalls w) (full : Function.Surjective w)
    {i : Matrix P B K} (hi : q * i = 1) : HasScalarLifts G q := by
  intro δ hδ
  by_contra hfail

  have bad : Fails G q δ := by
    intro j S a ha hS hne him
    exact le_of_not_gt (fun hl => hfail ⟨j,S,a,ha,hS,hne,him,hl⟩)
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (T.c / δ)
  let n := n₀ + 1
  have hn : 0 < n := Nat.succ_pos _
  have hpos : 0 < (n : ℝ)*δ - T.c :=
    sub_pos.mpr ((div_lt_iff₀ hδ).mp (hn₀.trans (by simp [n])))
  obtain ⟨m₀,hm₀⟩ := exists_nat_gt (2*T.C * T.R n / ((n : ℝ)*δ - T.c))
  let m := m₀ + 1
  have hm : 0 < m := Nat.succ_pos _
  obtain ⟨A,hA,hclose,h⟩ := T.build n m hn hm
  obtain ⟨E,hE⟩ := h.select balls full T.nonneg hm hA hclose
  have hu : (m : ℝ) * ((n : ℝ)*δ - T.c) ≤ 2*T.C * T.R n := by
    calc
      _ ≤ (m : ℝ) * (T.R n * E.layer.meanGain) :=
        mul_le_mul_of_nonneg_left (E.layer.comparison balls full hi bad E.pos) (Nat.cast_nonneg _)
      _ = (m : ℝ) * E.layer.meanGain * T.R n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hE (T.positive n hn).le
  exact (div_lt_iff₀ hpos).mp (hm₀.trans (show (m₀ : ℝ) < m by simp [m])) |>.not_ge hu

end LeanK6.Flag.TensorSlots
