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

public import LeanK6.Rigidity.PeriodMaps.BraidRestriction
public import LeanK6.Rigidity.PeriodMaps.FreeFactors
public import LeanK6.Rigidity.PeriodMaps.Commutant
public import LeanK6.Rigidity.PeriodMaps.WordGrowth
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 6100

namespace LeanK6.ColoredSpheres.Orbit
open Module
open scoped Classical

variable {k B D I : Type*} [Field k] [Ring B] [Algebra k B] {m : ℕ}

def starWord (x : I → D → B) (w : Words I m) (a : Words D m) : B :=
  word x (w ∘ Fin.revPerm) (a ∘ Fin.revPerm)

theorem starWord_succ (x : I → D → B) (w : Words I (m+1)) (a : Words D (m+1)) :
    starWord x w a = starWord x (Fin.tail w) (Fin.tail a) * x (w 0) (a 0) := by
  unfold starWord word
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
  simp only [Function.comp_apply, Fin.revPerm_apply, Fin.rev_last, Fin.rev_castSucc]
  rfl

def starColumns (k : Type*) [Field k] [Algebra k B] [Fintype I] (x : I → D → B) (m : ℕ) :
    (Words I m → B) →ₗ[k] (Words D m → B) :=
  columns k (fun w => starWord x w)

def terminal (I : Type*) (m : ℕ) : Words I m × I ≃ Words I (m+1) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => I))

theorem terminal_rev (w : Words I m) (i : I) :
    Fin.tail (terminal I m (w,i) ∘ Fin.revPerm) = w ∘ Fin.revPerm := by
  funext j
  change Fin.snoc (α := fun _ => I) w i (Fin.rev j.succ) = _
  rw [Fin.rev_succ,Fin.snoc_castSucc]
  rfl

theorem terminal_last (w : Words I m) (i : I) :
    (terminal I m (w,i) ∘ Fin.revPerm) 0 = i := by
  change Fin.snoc (α := fun _ => I) w i (Fin.rev 0) = i
  rw [Fin.rev_zero,Fin.snoc_last]

theorem starWord_terminal (x : I → D → B) (w : Words I m) (i : I)
    (a : Words D m) (d : D) :
    starWord x (terminal I m (w,i)) (terminal D m (a,d)) =
      x i d * starWord x w a := by
  rw [starWord,word_succ,terminal_last,terminal_last,terminal_rev,terminal_rev]
  rfl

theorem starColumns_terminal [Fintype I] [Fintype D] (x : I → D → B)
    {L : B →ₐ[k] End k (D → B)} (hl : Balanced.Compatible L (columns k x))
    (v : Words I (m+1) → B) (a : Words D m) (d : D) :
    starColumns k x (m+1) v (terminal D m (a,d)) =
      Balanced.combine (fun w : Words I m => starWord x w) hl
        (fun w i => v (terminal I m (w,i))) a d := by
  rw [Balanced.combine_apply,Finset.sum_apply]
  change (∑ w, starWord x w (terminal D m (a,d)) * v w) =
    ∑ w : Words I m, ∑ i, x i d * (starWord x w a * v (terminal I m (w,i)))
  rw [← Equiv.sum_comp (terminal I m)
    (fun w => starWord x w (terminal D m (a,d)) * v w),Fintype.sum_prod_type]
  simp only [starWord_terminal,mul_assoc]

theorem starColumns_injective [Fintype I] [Fintype D] (x : I → D → B)
    {L : B →ₐ[k] End k (D → B)} (hl : Balanced.Compatible L (columns k x))
    (eL : (D → B) ≃ₗ[k] (D → B)) (hL : ∀ b m d, eL (L b m) d = b * eL m d)
    (hi : Function.Injective (columns k x)) (m : ℕ) :
    Function.Injective (starColumns k x m) := by
  induction m with
  | zero =>
    intro v w h
    have e := congrFun h (fun i => Fin.elim0 i)
    funext i
    simpa [starColumns,columns,starWord,word,Subsingleton.elim i default] using e
  | succ m ih =>
    intro v w h
    have e : (fun a i => v (terminal I m (a,i))) = (fun a i => w (terminal I m (a,i))) := by
      apply Balanced.combine_injective (fun a : Words I m => starWord x a) hl ih hi eL hL
      funext a d
      rw [← starColumns_terminal,← starColumns_terminal,h]
    funext p
    obtain ⟨⟨a,i⟩,rfl⟩ := (terminal I m).surjective p
    exact congrFun (congrFun e a) i

def pairAt (i : Fin m) (a : Words D (m+1)) : D × D := (a i.castSucc, a i.succ)

def putPair (i : Fin m) (a : Words D (m+1)) (p : D × D) : Words D (m+1) :=
  fun j => if j = i.castSucc then p.1 else if j = i.succ then p.2 else a j

def adjacentSwap (i : Fin m) : Equiv.Perm (Fin (m+1)) := Equiv.swap i.castSucc i.succ

theorem putPair_self (i : Fin m) (a : Words D (m+1)) :
    putPair i a (pairAt i a) = a := by
  ext j
  unfold putPair pairAt
  split <;> simp_all

theorem putPair_swap (i : Fin m) (a : Words D (m+1)) :
    putPair i a (pairAt i a).swap = a ∘ adjacentSwap i := by
  ext j
  simp only [putPair, pairAt, Prod.fst_swap, Prod.snd_swap, Function.comp_apply, adjacentSwap]
  by_cases h : j = i.castSucc
  · subst j; simp
  by_cases h' : j = i.succ
  · rw [ite_eq_right h, ite_eq_left h', h', Equiv.swap_apply_right]
  rw [ite_eq_right h, ite_eq_right h', Equiv.swap_apply_of_ne_of_ne h h']

theorem pairAt_putPair (i : Fin m) (a : Words D (m+1)) (p : D × D) :
    pairAt i (putPair i a p) = p := by
  have h : i.succ ≠ i.castSucc := fun e => Nat.succ_ne_self i.val (congrArg Fin.val e)
  simp [pairAt, putPair, h]

theorem putPair_putPair (i : Fin m) (a : Words D (m+1)) (p q : D × D) :
    putPair i (putPair i a p) q = putPair i a q := by
  ext j
  unfold putPair
  split_ifs <;> rfl

theorem tail_putPair (i : Fin m) (a : Words D (m+2)) (p : D × D) :
    Fin.tail (putPair i.succ a p) = putPair i (Fin.tail a) p := by
  ext j
  change putPair i.succ a p j.succ = _
  simp only [putPair, Fin.castSucc_succ, Fin.succ_inj]
  rfl

theorem head_putPair (i : Fin m) (a : Words D (m+2)) (p : D × D) :
    putPair i.succ a p 0 = a 0 := by
  simp [putPair, Fin.castSucc_succ, Ne.symm (Fin.succ_ne_zero _)]

theorem putPair_zero (a : Words D (m+2)) (p : D × D) :
    putPair 0 a p =
      Fin.cons (α := fun _ => D) p.1 (Fin.cons (α := fun _ => D) p.2 (Fin.tail (Fin.tail a))) := by
  ext j
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun b => ?_) i) j
  · simp [putPair]
  · simp [putPair]
  · simp only [putPair, Fin.castSucc_zero, Fin.succ_ne_zero, Fin.succ_inj, ↓reduceIte, Fin.cons_succ]
    rfl

theorem starWord_pair (x : I → D → B) (i : Fin m) (w : Words I (m+1)) (a : Words D (m+1)) :
    ∃ l r : B, ∀ (p : I × I) (q : D × D),
      starWord x (putPair i w p) (putPair i a q) = l * (x p.2 q.2 * x p.1 q.1) * r := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨starWord x (Fin.tail (Fin.tail w)) (Fin.tail (Fin.tail a)), 1, ?_⟩
      intro p q
      simp only [putPair_zero, starWord_succ, Fin.tail_cons, Fin.cons_zero, mul_one, mul_assoc]
    · obtain ⟨l,r,h⟩ := ih j (Fin.tail w) (Fin.tail a)
      refine ⟨l,r * x (w 0) (a 0), ?_⟩
      intro p q
      rw [starWord_succ, head_putPair, head_putPair, tail_putPair, tail_putPair, h, mul_assoc]


abbrev PairSpace (k D : Type*) := D × D → k

def atPair (R : End k (PairSpace k D)) (i : Fin m) : End k (Functions k D (m+1)) :=
  LinearMap.pi fun a => (LinearMap.proj (pairAt i a)).comp
    (R.comp (LinearMap.pi fun q => LinearMap.proj (putPair i a q)))

theorem atPair_apply (R : End k (PairSpace k D)) (i : Fin m) (v : Functions k D (m+1))
    (a : Words D (m+1)) :
    atPair R i v a = R (v ∘ putPair i a) (pairAt i a) := rfl

theorem atPair_inverse (R S : End k (PairSpace k D)) (h : Function.LeftInverse S R)
    (i : Fin m) : Function.LeftInverse (atPair S i) (atPair R i) := by
  intro v
  funext a
  have eq : (atPair R i v ∘ putPair i a) = R (v ∘ putPair i a) := by
    funext p
    simp only [Function.comp_apply, atPair_apply, pairAt_putPair]
    rw [show putPair i (putPair i a p) = putPair i a from funext (putPair_putPair i a p)]
  rw [atPair_apply, eq, h, Function.comp_apply, putPair_self]

def adjacentBraid (R : PairSpace k D ≃ₗ[k] PairSpace k D) (i : Fin m) :
    Functions k D (m+1) ≃ₗ[k] Functions k D (m+1) where
  toLinearMap := atPair R.toLinearMap i
  invFun := atPair R.symm.toLinearMap i
  left_inv := atPair_inverse _ _ R.left_inv i
  right_inv := atPair_inverse R.symm.toLinearMap R.toLinearMap R.symm.left_inv i

def Interchanges (x : I → D → B) (R : End k (PairSpace k D)) : Prop :=
  ∀ (i j : I) (φ : B →ₗ[k] k),
    R (fun q => φ (x j q.2 * x i q.1)) = fun q => φ (x i q.2 * x j q.1)

theorem Interchanges.inverse {x : I → D → B} {R : PairSpace k D ≃ₗ[k] PairSpace k D}
    (h : Interchanges x R.toLinearMap) : Interchanges x R.symm.toLinearMap := by
  intro i j φ
  exact R.symm_apply_eq.mpr (h j i φ).symm

theorem tensor_exchange (x : I → D → B) (R : End k (PairSpace k D))
    (hR : Interchanges x R) (i : Fin m) (w : Words I (m+1)) (φ : B →ₗ[k] k) :
    atPair R i (φ ∘ starWord x w) = φ ∘ starWord x (w ∘ adjacentSwap i) := by
  funext a
  obtain ⟨l,r,h⟩ := starWord_pair x i w a
  have h₁ (q : D × D) := h (pairAt i w) q
  have h₂ := h (pairAt i w).swap (pairAt i a)
  simp only [putPair_self, putPair_swap, Prod.fst_swap, Prod.snd_swap] at h₁ h₂
  rw [atPair_apply, Function.comp_apply, h₂]
  simp only [Function.comp_def, h₁]
  exact congrFun (hR (pairAt i w).1 (pairAt i w).2
    (φ.comp ((LinearMap.mulRight k r).comp (LinearMap.mulLeft k l)))) (pairAt i a)

variable [Fintype I] [Fintype D]

theorem over_place (σ : Equiv.Perm (Fin m)) (v : Words I m → B) :
    over B (place k I m σ) v = fun w => v (w ∘ σ) := by
  funext w
  apply probe_ext (k := k)
  intro φ
  rw [over_probe]
  rfl

theorem braid_restricts (x : I → D → B) (R : End k (PairSpace k D))
    (hR : Interchanges x R) (i : Fin m) :
    Restricts (starColumns k x (m+1)) (atPair R i) (place k I (m+1) (adjacentSwap i)) := by
  intro v
  have col (c : Words I (m+1) → B) :
      starColumns k x (m+1) c = ∑ w, fun a => starWord x w a * c w := by
    funext a
    rw [Finset.sum_apply]
    rfl
  rw [over_place, col, col, map_sum]
  let s := adjacentSwap i
  rw [← Equiv.sum_comp (permute s) (fun w : Words I (m+1) =>
    fun a => starWord x w a * v (w ∘ s))]
  refine Finset.sum_congr rfl fun w _ => ?_
  have e : permute s w ∘ s = w := by
    ext j
    change w (Equiv.swap _ _ (Equiv.swap _ _ j)) = _
    rw [Equiv.swap_apply_self]
  rw [e]
  funext a
  apply probe_ext (k := k)
  intro φ
  rw [over_probe]
  exact congrFun (tensor_exchange x R hR i w (φ.comp (LinearMap.mulRight k (v w)))) a


def braidGenerator (R : PairSpace k D ≃ₗ[k] PairSpace k D) (s : Fin m × Bool) :
    End k (Functions k D (m+1)) :=
  if s.2 then (adjacentBraid R s.1).toLinearMap else (adjacentBraid R s.1).symm.toLinearMap

def braidOperators (R : PairSpace k D ≃ₗ[k] PairSpace k D) (m : ℕ) :
    Subalgebra k (End k (Functions k D (m+1))) :=
  Algebra.adjoin k (Set.range (braidGenerator R (m := m)))

theorem generates_places (m : ℕ) :
    Submonoid.closure (Set.range fun s : Fin m × Bool => adjacentSwap s.1) = ⊤ := by
  apply top_unique
  rw [← Equiv.Perm.mclosure_swap_castSucc_succ m]
  apply Submonoid.closure_mono
  rintro _ ⟨j,rfl⟩
  exact ⟨(j,false),rfl⟩

theorem braid_quotient [Nontrivial B] (x : I → D → B)
    {L : B →ₐ[k] End k (D → B)} (hl : Balanced.Compatible L (columns k x))
    (eL : (D → B) ≃ₗ[k] (D → B)) (hL : ∀ b m d, eL (L b m) d = b * eL m d)
    (hi : Function.Injective (columns k x)) (R : PairSpace k D ≃ₗ[k] PairSpace k D)
    (hneg : Interchanges x R.symm.toLinearMap) (m : ℕ) :
    ∃ π : braidOperators R m →ₐ[k] placeImage k I (m+1),
      Function.Surjective π ∧
      (∀ A, Restricts (starColumns k x (m+1)) A.val (π A).val) ∧
      ∀ s : Fin m × Bool,
        (π ⟨braidGenerator R s, Algebra.subset_adjoin (Set.mem_range_self s)⟩).val =
          place k I (m+1) (adjacentSwap s.1) := by
  refine permutation_quotient _ (starColumns_injective x hl eL hL hi (m+1))
    (braidGenerator R) _ (generates_places m) ?_
  rintro ⟨i, _ | _⟩
  · exact braid_restricts x _ hneg i
  · exact braid_restricts x _ (Interchanges.inverse (R := R.symm) hneg) i

omit [Fintype I] in
theorem place_dimension_of_quotient (R : PairSpace k D ≃ₗ[k] PairSpace k D)
    (π : braidOperators R m →ₐ[k] placeImage k I (m+1)) (hπ : Function.Surjective π) :
    finrank k (placeImage k I (m+1)) ≤ (Fintype.card D ^ (m+1)) ^ 2 := by
  have h₁ := LinearMap.finrank_le_finrank_of_surjective (f := π.toLinearMap) hπ
  have h₂ := Submodule.finrank_le (braidOperators R m).toSubmodule
  refine h₁.trans (h₂.trans ?_)
  change finrank k (Functions k D (m+1) →ₗ[k] Functions k D (m+1)) ≤ _
  rw [Module.finrank_linearMap]
  simp only [Functions, Words, finrank_fintype_fun_eq_card, Fintype.card_fun,
    Fintype.card_fin, pow_two, le_refl]

open Filter Topology in
theorem commutant_root_limit (I : Type*) [Fintype I] (hn : 0 < Fintype.card I) :
    Tendsto (fun m : ℕ =>
      (((Fintype.card I ^ 2 + m - 1).choose m : ℝ) ^ ((↑(m*2) : ℝ)⁻¹))) atTop (𝓝 1) := by
  let t := Fintype.card I ^ 2
  have lim : Tendsto (fun m : ℕ => (((m+1 : ℕ) : ℝ) ^ t) ^ ((↑(m*2) : ℝ)⁻¹)) atTop (𝓝 1) := by
    have h := (tendsto_rpow_div_mul_add (t : ℝ) 2 (-2) (by norm_num)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    refine h.congr' (Eventually.of_forall fun m => ?_)
    simp only [Function.comp_apply]
    rw [← Real.rpow_natCast_mul (by positivity),div_eq_mul_inv]
    have e : 2 * ((m+1 : ℕ) : ℝ) + -2 = (↑(m*2) : ℝ) := by
      push_cast
      ring
    rw [e]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun m => ?_) (Eventually.of_forall fun m => ?_)
  · have h : 0 < Fintype.card I ^ 2 := by positivity
    have hc : 1 ≤ (Fintype.card I ^ 2 + m - 1).choose m := Nat.choose_pos (by omega)
    exact Real.one_le_rpow (by exact_mod_cast hc) (by positivity)
  · refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    exact_mod_cast count_tuples I m

open Filter in
theorem bound_by_roots (I : Type*) [Fintype I] (d : ℕ)
    (h : ∀ m : ℕ, 0 < m → (Fintype.card I ^ m) ^ 2 ≤
      (d ^ m) ^ 2 * (Fintype.card I ^ 2 + m - 1).choose m) :
    Fintype.card I ≤ d := by
  rcases Nat.eq_zero_or_pos (Fintype.card I) with hn | hn
  · exact hn.le.trans (Nat.zero_le _)
  have lim := (commutant_root_limit I hn).const_mul (d : ℝ)
  have le : (Fintype.card I : ℝ) ≤ (d : ℝ) * 1 := by
    refine ge_of_tendsto lim ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have e : (Fintype.card I : ℝ) ^ (m*2) ≤ (d : ℝ) ^ (m*2) *
        ((Fintype.card I ^ 2 + m - 1).choose m : ℝ) := by
      rw [pow_mul,pow_mul]
      exact_mod_cast h m hm
    have hp : m*2 ≠ 0 := by omega
    have r := Real.rpow_le_rpow (by positivity) e (show 0 ≤ (↑(m*2) : ℝ)⁻¹ by positivity)
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.pow_rpow_inv_natCast (by positivity) hp,Real.pow_rpow_inv_natCast (by positivity) hp] at r
    exact r
  rw [mul_one] at le
  exact_mod_cast le

theorem rank_of_quotients [CharZero k] (R : PairSpace k D ≃ₗ[k] PairSpace k D)
    (h : ∀ m, ∃ π : braidOperators R m →ₐ[k] placeImage k I (m+1), Function.Surjective π) :
    Fintype.card I ≤ Fintype.card D := by
  apply bound_by_roots I (Fintype.card D)
  intro m hm
  cases m with
  | zero => exact False.elim (Nat.lt_irrefl 0 hm)
  | succ n =>
    obtain ⟨π,hπ⟩ := h n
    exact (image_bound k I (n+1)).trans
      (Nat.mul_le_mul_right _ (place_dimension_of_quotient R π hπ))

end LeanK6.ColoredSpheres.Orbit
end
