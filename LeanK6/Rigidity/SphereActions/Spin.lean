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

public import LeanK6.Rigidity.SphereActions.Turning
public import LeanK6.Rigidity.SphereActions.HalfTwist

@[expose] public section

set_option autoImplicit false

/-! §4.1. A rigid turn of the marks in a disk, with the other marks at rest.
When the disk lies in a vertical strip without other marks, the full turn
reads as the full twist of its strands. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Filter Set
open LeanK6.ColoredSpheres.Braid.DiskBraids
open LeanK6.PeriodMaps.Sphere.Geo
open scoped Classical

variable {m : ℕ}

theorem rank_eq {x : Conf m} {σ : Perm m} (h : ∀ i j, i < j → Front (x.val (σ j) - x.val (σ i))) :
    rank x = σ := by
  apply rank_unique
  intro i j hij
  have k := (rank_front x (σ i) (σ j)).mpr (h i j hij)
  rw [rank_lt] at k
  exact Prod.Lex.lt_iff.mpr k

theorem rank_ext {x y : Conf m} (h : ∀ i j, Front (x.val j - x.val i) ↔ Front (y.val j - y.val i)) :
    rank x = rank y := by
  apply rank_eq
  intro i j hij
  rw [h,← rank_front,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact hij

/-- A motion in which every pair of marks changes its order at most once
reads as the positive lift of the change of the order. -/
theorem flat_ordered {a b : ℝ} (hab : a ≤ b) (H : ℝ → Conf m)
    (mono : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ∀ i j, Front ((H a).val j - (H a).val i) →
      Front ((H s).val i - (H s).val j) → Front ((H t).val i - (H t).val j))
    (left : ∀ s, a ≤ s → s ≤ b → ∀ᶠ t in 𝓝 s, a ≤ t → t ≤ s → rank (H t) = rank (H s)) :
    (crossing m).Flat (fun s : Icc a b => H s) fun s => positive ((rank (H a))⁻¹ * rank (H s)) := by
  intro s
  filter_upwards [(continuous_subtypeVal.tendsto s).eventually (left s s.2.1 s.2.2)] with t ht
  change positive _ = positive _ * positive ((rank (H s))⁻¹ * rank (H t))
  rcases le_total t.val s.val with h | h
  · rw [ht t.2.1 h,inv_mul_cancel,positive.one,mul_one]
  · rw [positive.extend (x := (rank (H a))⁻¹ * rank (H s))]
    · congr 2
      group
    · intro p hp
      rw [mem_invset] at hp ⊢
      refine ⟨hp.1,?_⟩
      have h₁ := hp.2
      change (rank (H s)).symm (rank (H a) p.2) < (rank (H s)).symm (rank (H a) p.1) at h₁
      change (rank (H t)).symm (rank (H a) p.2) < (rank (H t)).symm (rank (H a) p.1)
      rw [rank_front] at h₁ ⊢
      refine mono s t s.2.1 h t.2.2 _ _ ?_ h₁
      rw [← rank_front,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
      exact hp.1

theorem transport_ordered {a b : ℝ} (hab : a ≤ b) {H : ℝ → Conf m} {f : ℝ → Disk m}
    (hf : (crossing m).Flat H f)
    (mono : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ∀ i j, Front ((H a).val j - (H a).val i) →
      Front ((H s).val i - (H s).val j) → Front ((H t).val i - (H t).val j))
    (left : ∀ s, a ≤ s → s ≤ b → ∀ᶠ t in 𝓝 s, a ≤ t → t ≤ s → rank (H t) = rank (H s)) :
    (f a)⁻¹ * f b = positive ((rank (H a))⁻¹ * rank (H b)) := by
  have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have h := (hf.comp (k := fun s : Icc a b => s.val) continuous_subtypeVal).transport
    (flat_ordered hab H mono left) ⟨a,le_rfl,hab⟩ ⟨b,hab,le_rfl⟩
  change (f a)⁻¹ * f b = (positive ((rank (H a))⁻¹ * rank (H a)))⁻¹ * _ at h
  rw [h,inv_mul_cancel,positive.one,inv_one,one_mul]

theorem spinBy_sub (θ : ℝ) (v w : ℂ) : spinBy θ (v-w) = spinBy θ v - spinBy θ w := mul_sub _ _ _

theorem spinBy_neg (θ : ℝ) (v : ℂ) : spinBy θ (-v) = -spinBy θ v := mul_neg _ _

theorem spinBy_zero (v : ℂ) : spinBy 0 v = v := by
  rw [spinBy,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul]

theorem spinBy_pi (v : ℂ) : spinBy Real.pi v = -v := by
  rw [spinBy,Complex.exp_pi_mul_I,neg_one_mul]

theorem spinBy_add (θ φ : ℝ) (v : ℂ) : spinBy (θ+φ) v = spinBy θ (spinBy φ v) := by
  rw [spinBy,spinBy,spinBy,← mul_assoc,← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem norm_spinBy (θ : ℝ) (v : ℂ) : ‖spinBy θ v‖ = ‖v‖ := by
  rw [spinBy,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]

theorem spinBy_continuous (v : ℂ) : Continuous fun θ : ℝ => spinBy θ v := by
  unfold spinBy
  fun_prop

theorem spinBy_injective (θ : ℝ) : Function.Injective (spinBy θ) :=
  mul_right_injective₀ (Complex.exp_ne_zero _)

/-- The marks of I lie closer to c than the other marks. -/
def Isolated (z : Conf m) (c : ℂ) (I : Set (Fin m)) : Prop :=
  ∀ i ∈ I, ∀ j ∉ I, ‖z.val i - c‖ < ‖z.val j - c‖

/-- The marks of I turn about c. -/
def spin (z : Conf m) {c : ℂ} {I : Set (Fin m)} (h : Isolated z c I) (θ : ℝ) : Conf m :=
  ⟨fun k => if k ∈ I then c + spinBy θ (z.val k - c) else z.val k,by
    intro i j e
    dsimp only at e
    split_ifs at e with hi hj hj
    · exact z.property (sub_left_injective (spinBy_injective θ (add_left_cancel e)))
    · have l := h i hi j hj
      rw [← e,add_sub_cancel_left,norm_spinBy] at l
      exact absurd l (lt_irrefl _)
    · have l := h j hj i hi
      rw [e,add_sub_cancel_left,norm_spinBy] at l
      exact absurd l (lt_irrefl _)
    · exact z.property e⟩

theorem spin_in {z : Conf m} {c : ℂ} {I : Set (Fin m)} (h : Isolated z c I) (θ : ℝ) {k : Fin m}
    (hk : k ∈ I) : (spin z h θ).val k = c + spinBy θ (z.val k - c) := ite_eq_left hk

theorem spin_out {z : Conf m} {c : ℂ} {I : Set (Fin m)} (h : Isolated z c I) (θ : ℝ) {k : Fin m}
    (hk : k ∉ I) : (spin z h θ).val k = z.val k := ite_eq_right hk

theorem spin_continuous {z : Conf m} {c : ℂ} {I : Set (Fin m)} (h : Isolated z c I) :
    Continuous (spin z h) := by
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  by_cases hk : k ∈ I
  · simp only [ite_eq_left hk]
    exact continuous_const.add (spinBy_continuous _)
  · simp only [ite_eq_right hk]
    exact continuous_const

theorem spin_zero {z : Conf m} {c : ℂ} {I : Set (Fin m)} (h : Isolated z c I) : spin z h 0 = z := by
  apply Subtype.ext
  funext k
  by_cases hk : k ∈ I
  · rw [spin_in h 0 hk,spinBy_zero,add_sub_cancel]
  · rw [spin_out h 0 hk]

theorem spin_isolated {z : Conf m} {c : ℂ} {I : Set (Fin m)} (h : Isolated z c I) (θ : ℝ) :
    Isolated (spin z h θ) c I := by
  intro i hi j hj
  rw [spin_in h θ hi,spin_out h θ hj,add_sub_cancel_left,norm_spinBy]
  exact h i hi j hj

theorem spin_add {z : Conf m} {c : ℂ} {I : Set (Fin m)} (h : Isolated z c I) (θ φ : ℝ) :
    spin (spin z h φ) (spin_isolated h φ) θ = spin z h (θ+φ) := by
  apply Subtype.ext
  funext k
  by_cases hk : k ∈ I
  · rw [spin_in _ _ hk,spin_in h _ hk,spin_in h _ hk,add_sub_cancel_left,spinBy_add]
  · rw [spin_out _ _ hk,spin_out h _ hk,spin_out h _ hk]

theorem spin_period {z : Conf m} {c : ℂ} {I : Set (Fin m)} (h : Isolated z c I) (θ : ℝ) :
    spin z h (θ + 2*Real.pi) = spin z h θ := by
  have e (v : ℂ) : spinBy (θ + 2*Real.pi) v = spinBy θ v := by
    rw [two_mul,spinBy_add,spinBy_add,spinBy_pi,spinBy_pi,neg_neg]
  apply Subtype.ext
  funext k
  by_cases hk : k ∈ I
  · rw [spin_in h _ hk,spin_in h _ hk,e]
  · rw [spin_out h _ hk,spin_out h _ hk]

/-- The disk lies in a vertical strip without other marks, and its marks
have the positions l, ..., l+t-1. -/
structure Strip (z : Conf m) (c : ℂ) (I : Set (Fin m)) (l t : ℕ) : Prop where
  bound : l+t ≤ m
  block : ∀ k, k ∈ I ↔ l ≤ ((rank z).symm k).val ∧ ((rank z).symm k).val < l+t
  strip : ∀ i ∈ I, ∀ j ∉ I, ‖z.val i - c‖ < |(z.val j - c).re|

variable {z : Conf m} {c : ℂ} {I : Set (Fin m)} {l t : ℕ}

theorem Strip.isolated (s : Strip z c I l t) : Isolated z c I := fun i hi j hj =>
  (s.strip i hi j hj).trans_le (Complex.abs_re_le_norm _)

section
variable (s : Strip z c I l t)
include s

theorem Strip.front_out {i j : Fin m} (hi : i ∈ I) (hj : j ∉ I) (θ : ℝ) :
    Front ((spin z s.isolated θ).val j - (spin z s.isolated θ).val i) ↔ 0 < (z.val j - c).re := by
  have h := s.strip i hi j hj
  have b : |(spinBy θ (z.val i - c)).re| ≤ ‖z.val i - c‖ :=
    (Complex.abs_re_le_norm _).trans_eq (norm_spinBy _ _)
  have e : ((spin z s.isolated θ).val j - (spin z s.isolated θ).val i).re =
      (z.val j - c).re - (spinBy θ (z.val i - c)).re := by
    rw [spin_in _ _ hi,spin_out _ _ hj,← sub_sub,Complex.sub_re]
  have b' := abs_le.mp b
  unfold Front
  rw [e]
  rcases le_or_gt (z.val j - c).re 0 with n | n
  · rw [abs_of_nonpos n] at h
    constructor
    · rintro (k | ⟨k,-⟩) <;> linarith
    · intro k; linarith
  · rw [abs_of_pos n] at h
    exact ⟨fun _ => n,fun _ => Or.inl (by linarith)⟩

theorem Strip.front_out' {i j : Fin m} (hi : i ∈ I) (hj : j ∉ I) (θ : ℝ) :
    Front ((spin z s.isolated θ).val i - (spin z s.isolated θ).val j) ↔ ¬ 0 < (z.val j - c).re := by
  rw [← s.front_out hi hj θ,front_not,neg_sub]
  exact sub_ne_zero.mpr fun e => hj ((spin z s.isolated θ).property e ▸ hi)

omit s in
theorem spin_sub (h : Isolated z c I) {i j : Fin m} (hi : i ∈ I) (hj : j ∈ I) (θ : ℝ) :
    (spin z h θ).val j - (spin z h θ).val i = spinBy θ (z.val j - z.val i) := by
  rw [spin_in _ _ hi,spin_in _ _ hj,add_sub_add_left_eq_sub,← spinBy_sub,sub_sub_sub_cancel_right]

theorem Strip.mono {θ φ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ φ) (h₂ : φ ≤ Real.pi) {i j : Fin m}
    (h : Front (z.val j - z.val i))
    (k : Front ((spin z s.isolated θ).val i - (spin z s.isolated θ).val j)) :
    Front ((spin z s.isolated φ).val i - (spin z s.isolated φ).val j) := by
  by_cases hi : i ∈ I
  · by_cases hj : j ∈ I
    · have ne : z.val j - z.val i ≠ 0 := (front_arg h).1
      have ne' (θ) : spinBy θ (z.val j - z.val i) ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) ne
      have q (θ : ℝ) : (spin z s.isolated θ).val i - (spin z s.isolated θ).val j =
          -spinBy θ (z.val j - z.val i) := by rw [← spin_sub s.isolated hi hj,neg_sub]
      rw [q,← front_not (ne' _),front_spin h h₀ (h₁.trans h₂)] at k
      rw [q,← front_not (ne' _),front_spin h (h₀.trans h₁) h₂]
      intro a
      exact k (by linarith)
    · rw [s.front_out' hi hj] at k ⊢
      exact k
  · by_cases hj : j ∈ I
    · rw [s.front_out hj hi] at k ⊢
      exact k
    · rw [spin_out _ _ hi,spin_out _ _ hj] at k ⊢
      exact k

theorem Strip.left {θ : ℝ} (h₂ : θ ≤ Real.pi) :
    ∀ᶠ φ in 𝓝 θ, 0 ≤ φ → φ ≤ θ → rank (spin z s.isolated φ) = rank (spin z s.isolated θ) := by
  have key : ∀ᶠ φ in 𝓝 θ, ∀ i j, 0 ≤ φ → φ ≤ θ →
      (Front ((spin z s.isolated φ).val j - (spin z s.isolated φ).val i) ↔
        Front ((spin z s.isolated θ).val j - (spin z s.isolated θ).val i)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hi : i ∈ I
    · by_cases hj : j ∈ I
      · by_cases e : i = j
        · subst e
          exact Eventually.of_forall fun φ _ _ => by rw [sub_self,sub_self]
        have ne : z.val j - z.val i ≠ 0 := sub_ne_zero.mpr fun q => e (z.property q).symm
        have base {v : ℂ} (hv : Front v) : ∀ᶠ φ in 𝓝 θ, 0 ≤ φ → φ ≤ θ →
            (Front (spinBy φ v) ↔ Front (spinBy θ v)) := by
          rcases le_or_gt (v.arg+θ) (Real.pi/2) with a | a
          · refine Eventually.of_forall fun φ h₀ h₁ => ?_
            rw [front_spin hv h₀ (h₁.trans h₂),front_spin hv (h₀.trans h₁) h₂]
            exact ⟨fun _ => a,fun _ => by linarith⟩
          · filter_upwards [lt_mem_nhds (show Real.pi/2 - v.arg < θ by linarith)] with φ hφ h₀ h₁
            rw [front_spin hv h₀ (h₁.trans h₂),front_spin hv (h₀.trans h₁) h₂]
            exact ⟨fun _ => by linarith,fun _ => by linarith⟩
        simp only [spin_sub s.isolated hi hj]
        by_cases f : Front (z.val j - z.val i)
        · exact base f
        · rw [front_not ne] at f
          filter_upwards [base f] with φ hφ h₀ h₁
          have q := hφ h₀ h₁
          have ne' (θ) : spinBy θ (z.val j - z.val i) ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) ne
          rw [spinBy_neg,spinBy_neg,← front_not (ne' _),← front_not (ne' _)] at q
          exact not_iff_not.mp q
      · exact Eventually.of_forall fun φ _ _ => by rw [s.front_out hi hj,s.front_out hi hj]
    · by_cases hj : j ∈ I
      · exact Eventually.of_forall fun φ _ _ => by rw [s.front_out' hj hi,s.front_out' hj hi]
      · refine Eventually.of_forall fun φ _ _ => ?_
        rw [spin_out _ _ hi,spin_out _ _ hj,spin_out _ _ hi,spin_out _ _ hj]
  filter_upwards [key] with φ hφ h₀ h₁
  exact rank_ext fun i j => hφ i j h₀ h₁

theorem Strip.rank_pi : rank (spin z s.isolated Real.pi) = rank z * flip l t s.bound := by
  apply rank_eq
  intro i j hij
  have pos (i : Fin m) : rank z i ∈ I ↔ l ≤ i.val ∧ i.val < l+t := by
    rw [s.block,Equiv.symm_apply_apply]
  have hij' : i.val < j.val := hij
  have fr {p q : Fin m} (h : p < q) : Front (z.val (rank z q) - z.val (rank z p)) := by
    rw [← rank_front,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact h
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
  by_cases hi : l ≤ i.val ∧ i.val < l+t
  · have vi : (flip l t s.bound i).val = l+(l+t-1-i.val) := by rw [flip_val,ite_eq_left hi]
    have mi : rank z (flip l t s.bound i) ∈ I := (pos _).mpr (by rw [vi]; omega)
    by_cases hj : l ≤ j.val ∧ j.val < l+t
    · have vj : (flip l t s.bound j).val = l+(l+t-1-j.val) := by rw [flip_val,ite_eq_left hj]
      have mj : rank z (flip l t s.bound j) ∈ I := (pos _).mpr (by rw [vj]; omega)
      rw [spin_sub s.isolated mi mj,spinBy_pi,neg_sub]
      exact fr (by rw [Fin.lt_def,vi,vj]; omega)
    · have vj : (flip l t s.bound j).val = j.val := by rw [flip_val,ite_eq_right hj]
      have mj : rank z (flip l t s.bound j) ∉ I := fun h => by
        have := (pos _).mp h
        rw [vj] at this
        exact hj this
      rw [s.front_out mi mj,← s.front_out mi mj 0,spin_zero]
      exact fr (by rw [Fin.lt_def,vi,vj]; omega)
  · have vi : (flip l t s.bound i).val = i.val := by rw [flip_val,ite_eq_right hi]
    have mi : rank z (flip l t s.bound i) ∉ I := fun h => by
      have := (pos _).mp h
      rw [vi] at this
      exact hi this
    by_cases hj : l ≤ j.val ∧ j.val < l+t
    · have vj : (flip l t s.bound j).val = l+(l+t-1-j.val) := by rw [flip_val,ite_eq_left hj]
      have mj : rank z (flip l t s.bound j) ∈ I := (pos _).mpr (by rw [vj]; omega)
      rw [s.front_out' mj mi,← s.front_out' mj mi 0,spin_zero]
      exact fr (by rw [Fin.lt_def,vi,vj]; omega)
    · have vj : (flip l t s.bound j).val = j.val := by rw [flip_val,ite_eq_right hj]
      have mj : rank z (flip l t s.bound j) ∉ I := fun h => by
        have := (pos _).mp h
        rw [vj] at this
        exact hj this
      rw [spin_out _ _ mi,spin_out _ _ mj]
      exact fr (by rw [Fin.lt_def,vi,vj]; omega)

theorem Strip.half_turn {f : ℝ → Disk m} (hf : (crossing m).Flat (spin z s.isolated) f) :
    (f 0)⁻¹ * f Real.pi = positive (flip l t s.bound) := by
  rw [transport_ordered Real.pi_pos.le hf (fun θ φ h₀ h₁ h₂ i j h k => ?_)
    (fun θ _ h₂ => s.left h₂),spin_zero,s.rank_pi,inv_mul_cancel_left]
  rw [spin_zero] at h
  exact s.mono h₀ h₁ h₂ h k

theorem Strip.half : Strip (spin z s.isolated Real.pi) c I l t where
  bound := s.bound
  block k := by
    have e : (rank (spin z s.isolated Real.pi)).symm k = flip l t s.bound ((rank z).symm k) := by
      rw [s.rank_pi]
      rfl
    rw [s.block,e,flip_val]
    split_ifs <;> omega
  strip i hi j hj := by
    rw [spin_in _ _ hi,spin_out _ _ hj,add_sub_cancel_left,norm_spinBy]
    exact s.strip i hi j hj

/-- The full turn of a disk in a strip is the full twist. -/
theorem Strip.full_turn {f : ℝ → Disk m} (hf : (crossing m).Flat (spin z s.isolated) f) :
    (f 0)⁻¹ * f (2*Real.pi) = twist m l t := by
  have h₂ : (crossing m).Flat (spin (spin z s.isolated Real.pi) s.half.isolated)
      (fun θ => f (θ+Real.pi)) := by
    have h := hf.comp (k := fun θ : ℝ => θ+Real.pi) (by fun_prop)
    have e : spin z s.isolated ∘ (fun θ : ℝ => θ+Real.pi) =
        spin (spin z s.isolated Real.pi) s.half.isolated := by
      funext θ
      exact (spin_add s.isolated θ Real.pi).symm
    rwa [e] at h
  have a := s.half_turn hf
  have b := s.half.half_turn h₂
  rw [zero_add,← two_mul] at b
  rw [← half_square l t s.bound,pow_two]
  nth_rw 1 [← a]
  rw [← b]
  group

end

end LeanK6.PeriodMaps.Spheres
end
