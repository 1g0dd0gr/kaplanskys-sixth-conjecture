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

public import LeanK6.Rigidity.SphereActions.Box

@[expose] public section

set_option autoImplicit false

/-! §4.1. The periods of the logarithms of the coordinates and of the scale
do not change the labels in the twisted group. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Filter
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo
open scoped Classical

theorem Above.between {N : ℕ} {p : Fin N → ℕ} {c a d : Fin N} (h : Above p c a)
    (hd : (c ≤ d ∧ d ≤ a) ∨ (a ≤ d ∧ d ≤ c)) : Above p c d := by
  intro k hk
  refine h k ?_
  simp only [Fin.le_def] at hd hk ⊢
  omega

variable {n r : ℕ}

namespace Frame
variable (c : Frame n r)

theorem lt_peak {a : Fin (n+1)} (h : a ≠ c.peak) : c.order a < c.order c.peak :=
  lt_of_le_of_ne (c.peak_le a) fun e => h (c.inj e)

/-- One coordinate is multiplied by z. -/
theorem climb_change {t t' : Fin (n+1) → ℂ} {K : Fin (n+1)} (hK : K ≠ c.peak) (z : ℂ)
    (h : t' K = z * t K) (h' : ∀ a, a ≠ K → t' a = t a) (a : Fin (n+1)) :
    climb c.order t' c.peak a =
      (if Above c.order K a then z else 1) * climb c.order t c.peak a := by
  have e (b : Fin (n+1)) : t' b = (if b = K then z else 1) * t b := by
    split_ifs with hb
    · rw [hb,h]
    · rw [h' b hb,one_mul]
  unfold climb
  simp only [e]
  rw [Finset.prod_mul_distrib,Finset.prod_ite_eq']
  congr 1
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,c.lt_peak hK,and_true]

end Frame

namespace Box
variable [NeZero r] {c : Frame n r} {t₀ : Fin n → ℂ} (B : Box c t₀)

theorem conf_gaps (p : B.S) {i j : Fin (n+2)} (h : i ≤ j) :
    (B.root p).conf.val j - (B.root p).conf.val i =
      ∑ a ∈ gaps i j, (Complex.exp p.val.2 * climb c.order (full c p.val) c.peak a) ^ r := by
  rw [Roots.conf_sub _ h]
  rcases h.eq_or_lt with rfl | h
  · have e : gaps i i = ∅ := by
      ext a
      rw [mem_gaps]
      simp only [Finset.notMem_empty,iff_false]
      omega
    rw [Roots.diag,zero_pow (NeZero.ne r),e,Finset.sum_empty]
  · rw [B.root_w p h,mul_pow,Frame.size_pow (B.full_domain p.property) (Fin.zero_le _) h
      (Fin.le_last _),Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => (mul_pow _ _ _).symm

/-- A change of one logarithm. -/
def bump (k : Fin n) (z : ℂ) : (Fin n → ℂ) × ℂ := (Pi.single k z,0)

theorem bump_zero (k : Fin n) : bump k 0 = 0 := by rw [bump,Pi.single_zero]; rfl

theorem bump_add (k : Fin n) (z w : ℂ) : bump k (z+w) = bump k z + bump k w := by
  rw [bump,Pi.single_add]
  exact Prod.ext rfl (add_zero _).symm

variable (c) in
theorem full_bump (p : (Fin n → ℂ) × ℂ) (k : Fin n) (z : ℂ) :
    full c (p + bump k z) (c.peak.succAbove k) = Complex.exp z * full c p (c.peak.succAbove k) := by
  rw [full,full,c.extend_apply,c.extend_apply]
  change Complex.exp (p.1 k + Pi.single (M := fun _ => ℂ) k z k) = _
  rw [Pi.single_eq_same,Complex.exp_add,mul_comm]

variable (c) in
theorem full_bump_other (p : (Fin n → ℂ) × ℂ) (k : Fin n) (z : ℂ) (a : Fin (n+1))
    (h : a ≠ c.peak.succAbove k) : full c (p + bump k z) a = full c p a := by
  rcases Fin.eq_self_or_eq_succAbove c.peak a with rfl | ⟨b,rfl⟩
  · rw [full,full,c.extend_peak,c.extend_peak]
  · have hb : b ≠ k := fun e => h (congrArg _ e)
    rw [full,full,c.extend_apply,c.extend_apply]
    change Complex.exp (p.1 b + Pi.single (M := fun _ => ℂ) k z b) = _
    rw [Pi.single_eq_of_ne hb,add_zero]

theorem bump_mem {k : Fin n} (hk : t₀ k = 0) {p : (Fin n → ℂ) × ℂ} (hp : p ∈ B.S) {z : ℂ}
    (hz : z.re ≤ 0) : p + bump k z ∈ B.S := by
  intro b
  change p.1 b + Pi.single (M := fun _ => ℂ) k z b ∈ _
  by_cases h : b = k
  · subst h
    rw [Pi.single_eq_same]
    exact (B.d b).turn hk _ (hp b) z hz
  · rw [Pi.single_eq_of_ne h,add_zero]
    exact hp b

/-- The marks next to the gaps below K. -/
def around (c : Frame n r) (K : Fin (n+1)) : Set (Fin (n+2)) :=
  {i | ∃ a, Above c.order K a ∧ (i = a.castSucc ∨ i = a.succ)}

omit [NeZero r] in
theorem around_gaps {K : Fin (n+1)} {i j : Fin (n+2)} (hi : i ∈ around c K) (hj : j ∈ around c K)
    {d : Fin (n+1)} (hd : d ∈ gaps i j) : Above c.order K d := by
  obtain ⟨a,ha,ia⟩ := hi
  obtain ⟨b,hb,jb⟩ := hj
  rw [mem_gaps] at hd
  have h₁ : a.val ≤ i.val := by
    rcases ia with rfl | rfl
    · exact le_rfl
    · rw [Fin.val_succ]; omega
  have h₂ : j.val ≤ b.val+1 := by
    rcases jb with rfl | rfl
    · rw [Fin.val_castSucc]; omega
    · exact le_rfl
  rcases le_total d K with e | e
  · exact ha.between (Or.inr ⟨Fin.le_def.mpr (by omega),e⟩)
  · exact hb.between (Or.inl ⟨e,Fin.le_def.mpr (by omega)⟩)

omit [NeZero r] in
theorem gaps_around {K : Fin (n+1)} {i j : Fin (n+2)} (h : i < j)
    (hK : ∀ d ∈ gaps i j, Above c.order K d) : i ∈ around c K ∧ j ∈ around c K := by
  have hv : i.val < j.val := h
  have hj := j.isLt
  constructor
  · exact ⟨⟨i.val,by omega⟩,hK _ (mem_gaps.mpr ⟨le_rfl,hv⟩),Or.inl (Fin.ext rfl)⟩
  · refine ⟨⟨j.val-1,by omega⟩,hK _ (mem_gaps.mpr ⟨by change i.val ≤ j.val-1; omega,
      by change j.val-1 < j.val; omega⟩),Or.inr (Fin.ext ?_)⟩
    change j.val = j.val-1+1
    omega

section Coord
variable {k : Fin n} (hk : t₀ k = 0) (q : B.S)

/-- The gaps outside of the cluster. -/
def outer (K : Fin (n+1)) (q : B.S) (a : Fin (n+1)) : ℂ := if Above c.order K a then 0 else
  (Complex.exp q.val.2 * climb c.order (full c q.val) c.peak a) ^ r

/-- The gaps in the cluster. -/
def inner (K : Fin (n+1)) (q : B.S) (a : Fin (n+1)) : ℂ := if Above c.order K a then
  (Complex.exp q.val.2 * climb c.order (full c q.val) c.peak a) ^ r else 0

/-- The position of the cluster. -/
def base (K : Fin (n+1)) (q : B.S) (i : Fin (n+2)) : ℂ := ∑ a ∈ gaps 0 i, B.outer K q a

/-- The position in the cluster. -/
def offset (K : Fin (n+1)) (q : B.S) (i : Fin (n+2)) : ℂ := ∑ a ∈ gaps 0 i, B.inner K q a

theorem base_sub (K : Fin (n+1)) {i j : Fin (n+2)} (h : i ≤ j) :
    B.base K q j - B.base K q i = ∑ a ∈ gaps i j, B.outer K q a :=
  sub_eq_of_eq_add' (Frame.gaps_split (B.full_domain q.property) (Fin.zero_le _) h _)

theorem offset_sub (K : Fin (n+1)) {i j : Fin (n+2)} (h : i ≤ j) :
    B.offset K q j - B.offset K q i = ∑ a ∈ gaps i j, B.inner K q a :=
  sub_eq_of_eq_add' (Frame.gaps_split (B.full_domain q.property) (Fin.zero_le _) h _)

theorem outer_inner (K a : Fin (n+1)) : B.outer K q a + B.inner K q a =
    (Complex.exp q.val.2 * climb c.order (full c q.val) c.peak a) ^ r := by
  unfold outer inner
  split_ifs <;> simp

theorem base_around {K : Fin (n+1)} {i j : Fin (n+2)} (hi : i ∈ around c K)
    (hj : j ∈ around c K) : B.base K q i = B.base K q j := by
  have key {i j : Fin (n+2)} (hi : i ∈ around c K) (hj : j ∈ around c K) (h : i ≤ j) :
      B.base K q i = B.base K q j := by
    have e := B.base_sub q K h
    rw [Finset.sum_eq_zero (f := B.outer K q) fun a ha => ite_eq_left (around_gaps hi hj ha)] at e
    exact (sub_eq_zero.mp e).symm
  rcases le_total i j with h | h
  · exact key hi hj h
  · exact (key hj hi h).symm

theorem offset_around {K : Fin (n+1)} {i j : Fin (n+2)} (hi : i ∈ around c K)
    (hj : j ∈ around c K) (ne : i ≠ j) : B.offset K q i ≠ B.offset K q j := by
  have key {i j : Fin (n+2)} (hi : i ∈ around c K) (hj : j ∈ around c K) (h : i < j) :
      B.offset K q i ≠ B.offset K q j := by
    intro e
    have a := B.base_sub q K h.le
    have b := B.offset_sub q K h.le
    rw [B.base_around q hi hj,sub_self] at a
    rw [e,sub_self] at b
    have t := B.conf_gaps q h.le
    simp only [← B.outer_inner q K] at t
    rw [Finset.sum_add_distrib,← a,← b,add_zero,sub_eq_zero] at t
    exact h.ne ((B.root q).conf.property t.symm)
  rcases lt_or_gt_of_ne ne with h | h
  · exact key hi hj h
  · exact (key hj hi h).symm

include hk in
/-- The positions of the clusters are different. -/
theorem base_ne {i j : Fin (n+2)} (ne : i ≠ j)
    (h : ¬ (i ∈ around c (c.peak.succAbove k) ∧ j ∈ around c (c.peak.succAbove k))) :
    B.base (c.peak.succAbove k) q i ≠ B.base (c.peak.succAbove k) q j := by
  let K := c.peak.succAbove k
  have hK : K ≠ c.peak := Fin.succAbove_ne _ _
  let t' : Fin (n+1) → ℂ := Function.update (full c q.val) K 0
  have ht' : t' ∈ c.domain := by
    have e : t' = c.extend (Function.update (fun b => Complex.exp (q.val.1 b)) k 0) := by
      funext a
      rcases Fin.eq_self_or_eq_succAbove c.peak a with rfl | ⟨b,rfl⟩
      · rw [c.extend_peak,show t' c.peak = _ from Function.update_of_ne hK.symm _ _,full,
          c.extend_peak]
      · rw [c.extend_apply]
        by_cases hb : b = k
        · subst hb
          rw [Function.update_self]
          exact Function.update_self _ _ _
        · rw [Function.update_of_ne hb]
          refine (Function.update_of_ne (fun e => hb ?_) _ _).trans (c.extend_apply _ _)
          exact Fin.succAbove_right_injective e
    rw [e]
    refine B.dom _ fun b => ?_
    by_cases hb : b = k
    · subst hb
      rw [Function.update_self,← hk]
      exact (B.d b).center
    · rw [Function.update_of_ne hb]
      exact (B.d b).exp _ (q.property b)
  have cl (a : Fin (n+1)) := c.climb_change (t := full c q.val) (t' := t') hK 0
    (by rw [zero_mul]; exact Function.update_self _ _ _)
    (fun b hb => Function.update_of_ne hb _ _) a
  have key {i j : Fin (n+2)} (l : i < j) (h : ¬ (i ∈ around c K ∧ j ∈ around c K)) :
      B.base K q i ≠ B.base K q j := by
    intro e
    have a := B.base_sub q K l.le
    rw [e,sub_self] at a
    have b := Frame.size_pow ht' (Fin.zero_le _) l (Fin.le_last _)
    have s : ∑ a ∈ gaps i j, B.outer K q a = Complex.exp q.val.2 ^ r *
        c.size 0 (Fin.last (n+1)) i j t' ^ r := by
      rw [b,Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      change B.outer K q a = _ * climb c.order t' c.peak a ^ r
      rw [cl,outer]
      split_ifs
      · rw [zero_mul,zero_pow (NeZero.ne r),mul_zero]
      · rw [one_mul,mul_pow]
    rw [s] at a
    have nt : ¬ Above c.order K (top c.order i j) := fun ab =>
      h (gaps_around l fun d hd => ab.trans (top_above c.order l hd))
    have nz : c.size 0 (Fin.last (n+1)) i j t' ≠ 0 := by
      refine mul_ne_zero ?_ (Frame.branch_ne ht' l)
      change climb c.order t' c.peak (top c.order i j) ≠ 0
      rw [cl,ite_eq_right nt,one_mul]
      exact Frame.climb_ne (full_ne c q.val) _ _
    exact mul_ne_zero (pow_ne_zero r (Complex.exp_ne_zero _)) (pow_ne_zero r nz) a.symm
  rcases lt_or_gt_of_ne ne with l | l
  · exact key l h
  · exact (key l fun e => h ⟨e.2,e.1⟩).symm

end Coord
section Periods
variable {F : B.S → Bar (n+2) r} (hF : (bars (n+2) r).Flat B.root F)

omit [NeZero r] in
theorem exists_small {ι : Type*} [Finite ι] (x y : ι → ℝ) (hy : ∀ i, 0 < y i) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ i, η * x i < y i := by
  have ev : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ i, η * x i < y i := by
    refine eventually_all.mpr fun i => nhdsWithin_le_nhds ?_
    have t : Tendsto (fun η : ℝ => η * x i) (𝓝 0) (𝓝 (0 * x i)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at t
    exact t.eventually (gt_mem_nhds (hy i))
  have ev₁ : ∀ᶠ η : ℝ in 𝓝[>] 0, η ≤ 1 := nhdsWithin_le_nhds (Iic_mem_nhds one_pos)
  obtain ⟨η,⟨a,b⟩,c⟩ := ((ev.and ev₁).and self_mem_nhdsWithin).exists
  exact ⟨η,c,b,a⟩

omit [NeZero r] in
theorem exp_turn (θ : ℝ) : Complex.exp ((θ : ℂ) * Complex.I) ^ r =
    Complex.exp (((r * θ : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

omit [NeZero r] in
theorem root_conf_all {H : Conf (n+2)} {K : Conf (n+2)}
    (h : ∀ i j, i ≤ j → H.val j - H.val i = K.val j - K.val i) (i j : Fin (n+2)) :
    H.val j - H.val i = K.val j - K.val i := by
  rcases le_total i j with e | e
  · exact h i j e
  · rw [← neg_sub,h j i e,neg_sub]

include hF in
/-- The loop about the divisor of a vanishing coordinate. -/
theorem coord_loop {k : Fin n} (hk : t₀ k = 0) :
    ∃ p : B.S, ∀ h : p.val + bump k (2*Real.pi*Complex.I) ∈ B.S, F ⟨_,h⟩ = F p := by
  obtain ⟨q₀,hq₀⟩ := B.S_nonempty
  let q : B.S := ⟨q₀,hq₀⟩
  let K := c.peak.succAbove k
  have hK : K ≠ c.peak := Fin.succAbove_ne _ _
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos r)
  let ι := {p : Fin (n+2) × Fin (n+2) // p.1 ≠ p.2 ∧ ¬ (p.1 ∈ around c K ∧ p.2 ∈ around c K)}
  obtain ⟨η,h₀,h₁,small⟩ := exists_small (ι := ι)
    (fun p => ‖B.offset K q p.val.1‖ + ‖B.offset K q p.val.2‖)
    (fun p => ‖B.base K q p.val.1 - B.base K q p.val.2‖)
    fun p => norm_pos_iff.mpr (sub_ne_zero.mpr (B.base_ne hk q p.property.1 p.property.2))
  let ρ : ℝ := Real.log η / r
  have hρ : ρ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos h₀.le h₁) hr.le
  have pow : Complex.exp (ρ : ℂ) ^ r = (η : ℂ) := by
    rw [← Complex.ofReal_exp,← Complex.ofReal_pow,← Real.exp_nat_mul,mul_div_cancel₀ _ hr.ne',
      Real.exp_log h₀]
  have mem (θ : ℝ) : q.val + bump k ((ρ : ℂ) + θ * Complex.I) ∈ B.S :=
    B.bump_mem hk q.property (by simpa using hρ)
  let path (θ : ℝ) : B.S := ⟨_,mem θ⟩
  have hp : Continuous path := by
    refine Continuous.subtype_mk (continuous_const.add (Continuous.prodMk ?_ continuous_const)) _
    refine continuous_pi fun b => ?_
    by_cases hb : b = k
    · subst hb
      simp only [Pi.single_eq_same]
      fun_prop
    · simp only [Pi.single_eq_of_ne hb]
      exact continuous_const
  have b : Bunch (B.base K q) (fun i => (η : ℂ) * B.offset K q i) (around c K)
      (B.base K q K.castSucc) := by
    have mK : K.castSucc ∈ around c K := ⟨K,Above.refl _ _,Or.inl rfl⟩
    refine ⟨fun i hi => B.base_around q hi mK,fun i hi j hj ne e => ?_,fun i j ne h => ?_⟩
    · exact B.offset_around q hi hj ne (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h₀.ne') e)
    · have s := small ⟨(i,j),ne,h⟩
      dsimp only at s
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg h₀.le,← mul_add]
      exact s
  have gap (θ : ℝ) (a : Fin (n+1)) :
      (Complex.exp (path θ).val.2 * climb c.order (full c (path θ).val) c.peak a) ^ r =
        B.outer K q a + spinBy (r*θ) ((η : ℂ) * B.inner K q a) := by
    have e₂ : (path θ).val.2 = q.val.2 := add_zero _
    rw [e₂,c.climb_change (t := full c q.val) hK _ (full_bump c q.val k _)
      (fun a ha => full_bump_other c q.val k _ a ha),outer,inner,spinBy]
    split_ifs
    · rw [zero_add,mul_pow,mul_pow,mul_pow,Complex.exp_add,mul_pow,pow,exp_turn]
      ring
    · rw [one_mul,mul_zero,mul_zero,add_zero]
  have conf (θ : ℝ) (i j : Fin (n+2)) :
      (B.root (path θ)).conf.val j - (B.root (path θ)).conf.val i =
        (b.orbit (r*θ)).val j - (b.orbit (r*θ)).val i := by
    refine root_conf_all (fun i j hij => ?_) i j
    rw [B.conf_gaps _ hij,Finset.sum_congr rfl fun a _ => gap θ a,Finset.sum_add_distrib,
      ← B.base_sub q K hij,b.orbit_val,b.orbit_val]
    have s : ∑ a ∈ gaps i j, spinBy (r*θ) ((η : ℂ) * B.inner K q a) =
        spinBy (r*θ) ((η : ℂ) * (B.offset K q j - B.offset K q i)) := by
      rw [B.offset_sub q K hij]
      unfold spinBy
      rw [Finset.mul_sum,Finset.mul_sum]
    rw [s,mul_sub,spinBy_sub]
    ring
  have t := b.trivial (B.root_continuous.comp hp) conf (hF.comp hp)
  refine ⟨path 0,fun h => ?_⟩
  change F (path 0) = F (path (2*Real.pi)) at t
  rw [t]
  refine congrArg F (Subtype.ext ?_)
  change q.val + bump k ((ρ : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) + bump k (2*Real.pi*Complex.I) =
    q.val + bump k ((ρ : ℂ) + ((2*Real.pi : ℝ) : ℂ) * Complex.I)
  rw [add_assoc,← bump_add]
  congr 2
  push_cast
  ring

include hF in
/-- The loop of the scale. -/
theorem scale_loop :
    ∃ p : B.S, ∀ h : p.val + ((0 : Fin n → ℂ),2*Real.pi*Complex.I) ∈ B.S, F ⟨_,h⟩ = F p := by
  obtain ⟨q₀,hq₀⟩ := B.S_nonempty
  let q : B.S := ⟨q₀,hq₀⟩
  have mem (θ : ℝ) : q.val + ((0 : Fin n → ℂ),(θ : ℂ) * Complex.I) ∈ B.S := fun k => by
    change q.val.1 k + 0 ∈ _
    rw [add_zero]
    exact q.property k
  let path (θ : ℝ) : B.S := ⟨_,mem θ⟩
  have hp : Continuous path := by
    refine Continuous.subtype_mk (continuous_const.add (Continuous.prodMk continuous_const ?_)) _
    fun_prop
  have b : Bunch (fun _ => 0) (B.root q).conf.val Set.univ 0 :=
    ⟨fun _ _ => rfl,fun i _ j _ ne e => ne ((B.root q).conf.property e),
      fun i j _ h => absurd ⟨Set.mem_univ i,Set.mem_univ j⟩ h⟩
  have full_eq (θ : ℝ) : full c (path θ).val = full c q.val := by
    unfold full
    congr 1
    funext k
    change Complex.exp (q.val.1 k + 0) = _
    rw [add_zero]
  have conf (θ : ℝ) (i j : Fin (n+2)) :
      (B.root (path θ)).conf.val j - (B.root (path θ)).conf.val i =
        (b.orbit (r*θ)).val j - (b.orbit (r*θ)).val i := by
    refine root_conf_all (fun i j hij => ?_) i j
    rw [B.conf_gaps _ hij,full_eq,b.orbit_val,b.orbit_val,zero_add,zero_add,← spinBy_sub,
      B.conf_gaps q hij,spinBy,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    change (Complex.exp (q.val.2 + (θ : ℂ) * Complex.I) * _) ^ r = _
    rw [Complex.exp_add,mul_pow,mul_pow,mul_pow,exp_turn]
    ring
  have t := b.trivial (B.root_continuous.comp hp) conf (hF.comp hp)
  refine ⟨path 0,fun h => ?_⟩
  change F (path 0) = F (path (2*Real.pi)) at t
  rw [t]
  refine congrArg F (Subtype.ext ?_)
  change q.val + ((0 : Fin n → ℂ),((0 : ℝ) : ℂ) * Complex.I) + ((0 : Fin n → ℂ),2*Real.pi*Complex.I) =
    q.val + ((0 : Fin n → ℂ),((2*Real.pi : ℝ) : ℂ) * Complex.I)
  rw [add_assoc]
  congr 1
  refine Prod.ext (add_zero _) ?_
  change ((0 : ℝ) : ℂ) * Complex.I + 2*Real.pi*Complex.I = ((2*Real.pi : ℝ) : ℂ) * Complex.I
  push_cast
  ring

/-- The translations which preserve F. -/
def periods (F : B.S → Bar (n+2) r) : AddSubgroup ((Fin n → ℂ) × ℂ) where
  carrier := {v | (∀ p, p + v ∈ B.S ↔ p ∈ B.S) ∧
    ∀ p (h : p ∈ B.S) (h' : p + v ∈ B.S), F ⟨p+v,h'⟩ = F ⟨p,h⟩}
  zero_mem' := ⟨fun p => by rw [add_zero],fun p h h' => congrArg F (Subtype.ext (add_zero p))⟩
  add_mem' := by
    rintro v w ⟨v₁,v₂⟩ ⟨w₁,w₂⟩
    refine ⟨fun p => by rw [← add_assoc,w₁,v₁],fun p h h' => ?_⟩
    have hv := (v₁ p).mpr h
    have hw := (w₁ (p+v)).mpr hv
    rw [← v₂ p h hv,← w₂ (p+v) hv hw]
    exact congrArg F (Subtype.ext (add_assoc _ _ _).symm)
  neg_mem' := by
    rintro v ⟨v₁,v₂⟩
    have m (p) : p + -v ∈ B.S ↔ p ∈ B.S := by
      rw [← v₁ (p + -v),neg_add_cancel_right]
    refine ⟨m,fun p h h' => ?_⟩
    have a := v₂ (p + -v) h' (by rw [neg_add_cancel_right]; exact h)
    rw [← a]
    exact congrArg F (Subtype.ext (neg_add_cancel_right p v))

include hF in
/-- A translation by a period of the parametrization preserves F as soon as
it does so at one point. -/
theorem mem_periods {v : (Fin n → ℂ) × ℂ} (hv : ∀ p, p + v ∈ B.S ↔ p ∈ B.S)
    (e₁ : ∀ k, Complex.exp (v.1 k) = 1) (e₂ : Complex.exp v.2 = 1)
    (h : ∃ p : B.S, ∀ h : p.val + v ∈ B.S, F ⟨_,h⟩ = F p) : v ∈ B.periods F := by
  let shift (p : B.S) : B.S := ⟨p.val+v,(hv p).mpr p.property⟩
  have hs : Continuous shift :=
    Continuous.subtype_mk (continuous_subtypeVal.add continuous_const) _
  have same : B.root ∘ shift = B.root := by
    funext p
    refine B.root_eq (B.root_mem p) _ (fun k => ?_) ?_
    · change Complex.exp (p.val.1 k + v.1 k) = _
      rw [Complex.exp_add,e₁,mul_one,root_coord]
    · change Complex.exp (p.val.2 + v.2) = _
      rw [Complex.exp_add,e₂,mul_one,root_peak]
  have g := hF.comp hs
  rw [same] at g
  obtain ⟨p,hp⟩ := h
  have u := g.unique hF (s := p) (hp _)
  exact ⟨hv,fun p h _ => congrFun u ⟨p,h⟩⟩

include hF in
/-- F only depends on the open sphere. -/
theorem same {p q : B.S} (e : B.root p = B.root q) : F p = F q := by
  have hk (k : Fin n) : Complex.exp (p.val.1 k) = Complex.exp (q.val.1 k) := by
    rw [← root_coord,← root_coord,e]
  have hs : Complex.exp p.val.2 = Complex.exp q.val.2 := by
    rw [← root_peak,← root_peak,e]
  choose N hN using fun k => Complex.exp_eq_exp_iff_exists_int.mp (hk k)
  obtain ⟨M,hM⟩ := Complex.exp_eq_exp_iff_exists_int.mp hs
  have one : Complex.exp (2*Real.pi*Complex.I) = 1 := Complex.exp_two_pi_mul_I
  have gen (k : Fin n) : N k • bump k (2*Real.pi*Complex.I) ∈ B.periods F := by
    by_cases hz : t₀ k = 0
    · refine zsmul_mem (B.mem_periods hF (fun p => ⟨fun h => ?_,fun h => ?_⟩) (fun b => ?_)
        Complex.exp_zero (B.coord_loop hF hz)) _
      · have := B.bump_mem hz h (z := -(2*Real.pi*Complex.I)) (by simp)
        rwa [add_assoc,← bump_add,add_neg_cancel,bump_zero,add_zero] at this
      · exact B.bump_mem hz h (by simp)
      · change Complex.exp (Pi.single (M := fun _ => ℂ) k _ b) = 1
        by_cases hb : b = k
        · subst hb
          rw [Pi.single_eq_same,one]
        · rw [Pi.single_eq_of_ne hb,Complex.exp_zero]
    · have z := (B.d k).inj hz _ (p.property k) _ (q.property k) (hk k)
      have hNk := hN k
      rw [z,left_eq_add] at hNk
      have : N k = 0 := by
        rcases mul_eq_zero.mp hNk with h | h
        · exact Int.cast_eq_zero.mp h
        · exact absurd h Complex.two_pi_I_ne_zero
      rw [this,zero_smul]
      exact zero_mem _
  have gs : M • ((0 : Fin n → ℂ),2*Real.pi*Complex.I) ∈ B.periods F := by
    refine zsmul_mem (B.mem_periods hF (fun p => ?_) (fun b => Complex.exp_zero) one
      (B.scale_loop hF)) _
    have (k : Fin n) : (p + ((0 : Fin n → ℂ),2*Real.pi*Complex.I)).1 k = p.1 k := add_zero _
    simp only [S,Set.mem_setOf_eq,this]
  have total := add_mem (sum_mem fun k (_ : k ∈ Finset.univ) => gen k) gs
  have e : p.val = q.val + (∑ k, N k • bump k (2*Real.pi*Complex.I) +
      M • ((0 : Fin n → ℂ),2*Real.pi*Complex.I)) := by
    refine Prod.ext (funext fun b => ?_) ?_
    · change p.val.1 b = q.val.1 b + ((∑ k, N k • bump k (2*Real.pi*Complex.I)).1 b +
        (M • (0 : Fin n → ℂ)) b)
      rw [hN b,smul_zero,Pi.zero_apply,add_zero,Prod.fst_sum,Finset.sum_apply]
      congr 1
      rw [Finset.sum_eq_single b]
      · change _ = N b • Pi.single (M := fun _ => ℂ) b _ b
        rw [Pi.single_eq_same,zsmul_eq_mul]
      · intro k _ hb
        change N k • Pi.single (M := fun _ => ℂ) k _ b = 0
        rw [Pi.single_eq_of_ne hb.symm,smul_zero]
      · exact fun h => absurd (Finset.mem_univ b) h
    · change p.val.2 = q.val.2 + ((∑ k, N k • bump k (2*Real.pi*Complex.I)).2 +
        M • (2*Real.pi*Complex.I))
      have z : (∑ k, N k • bump k (2*Real.pi*Complex.I)).2 = 0 := by
        rw [Prod.snd_sum]
        exact Finset.sum_eq_zero fun k _ => smul_zero _
      rw [hM,z,zero_add,zsmul_eq_mul]
  have h' : q.val + (∑ k, N k • bump k (2*Real.pi*Complex.I) +
      M • ((0 : Fin n → ℂ),2*Real.pi*Complex.I)) ∈ B.S := e ▸ p.property
  rw [← total.2 q.val q.property h']
  exact congrArg F (Subtype.ext e)

end Periods

end Box
end LeanK6.PeriodMaps.Spheres
end
