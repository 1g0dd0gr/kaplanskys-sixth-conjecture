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

public import LeanK6.Rigidity.SphereActions.Stacks
public import LeanK6.Rigidity.Boundary.Coarse
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace LeanK6.Divisibility.BoundaryRigidity.PowerSumCurve
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Topology Filter

/-!
The fourth point on the sphere is the outside mark. For the other three use
x = w₀₁, y = w₁₂ and z = w₀₂. The equation is xʳ+yʳ=zʳ.
Compactness of the normalized triples keeps the nodal fibres in the argument.
-/

abbrev Triple := ℂ × ℂ × ℂ

def pt (v : Triple) (i j : Fin 3) : ℂ :=
  if i = j then 0 else if i ≠ 2 ∧ j ≠ 2 then v.1
  else if i ≠ 0 ∧ j ≠ 0 then v.2.1 else v.2.2

def ratios (v : Triple) : Ratios 3 := fun i j k =>
  if i = j ∨ i = k then ↑(0:ℂ)
  else if j = k then ↑(1:ℂ) else quot (pt v i j) (pt v i k)

variable {r : ℕ} [NeZero r]

def good (r : ℕ) (v : Triple) : Prop :=
  v.1 ^ r + v.2.1 ^ r = v.2.2 ^ r ∧ v ≠ 0

theorem faces {v : Triple} (hv : good r v) :
    (v.1 ≠ 0 ∨ v.2.1 ≠ 0) ∧ (v.1 ≠ 0 ∨ v.2.2 ≠ 0) ∧
    (v.2.1 ≠ 0 ∨ v.2.2 ≠ 0) := by
  obtain ⟨e,n⟩ := hv
  refine ⟨or_iff_not_imp_left.mpr fun h h' => n ?_, or_iff_not_imp_left.mpr fun h h' => n ?_,
    or_iff_not_imp_left.mpr fun h h' => n ?_⟩
  all_goals
    simp only [not_not] at h
    simp only [h,h', zero_pow (NeZero.ne r),zero_add,add_zero] at e
  · exact Prod.ext h (Prod.ext h' (eq_zero_of_pow_eq_zero e.symm))
  · exact Prod.ext h (Prod.ext (eq_zero_of_pow_eq_zero e) h')
  · exact Prod.ext (eq_zero_of_pow_eq_zero e) (Prod.ext h h')

theorem pt_continuous (i j : Fin 3) : Continuous (fun v => pt v i j) := by
  unfold pt
  split_ifs <;> fun_prop

theorem faces_coords {v : Triple} (hv : good r v) {i j k : Fin 3}
    (h : ¬ (i = j ∨ i = k)) (h' : j ≠ k) : pt v i j ≠ 0 ∨ pt v i k ≠ 0 := by
  obtain ⟨a,b,c⟩ := faces hv
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact (h (by decide)).elim | exact (h' (by decide)).elim
          | exact a | exact b | exact c | exact a.symm | exact b.symm | exact c.symm

theorem ratios_continuousAt {v : Triple} (hv : good r v) : ContinuousAt ratios v := by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  apply continuousAt_pi.mpr
  intro k
  unfold ratios
  split_ifs with h h'
  · exact continuousAt_const
  · exact continuousAt_const
  · exact (quot_continuousAt (faces_coords hv h h')).comp
      (f := fun x : Triple => (pt x i j, pt x i k))
      ((pt_continuous i j).continuousAt.prodMk_nhds (pt_continuous i k).continuousAt)

omit [NeZero r] in
theorem roots_pt (u : Roots 3 r) (i j : Fin 3) :
    pt (u.w 0 1, u.w 1 2, u.w 0 2) i j = u.w i j := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact u.symm _ _ | exact (u.diag _).symm

omit [NeZero r] in
theorem ratios_of (u : Roots 3 r) :
    ratios (u.w 0 1, u.w 1 2, u.w 0 2) = u.ratio := by
  funext i j k
  unfold ratios Roots.ratio
  split_ifs with h h'
  · rcases h with rfl|rfl <;> simp [u.diag]
  · subst k
    rw [div_self (u.ne i j (fun e => h (Or.inl e)))]
  · rw [roots_pt,roots_pt,quot_of_ne (u.ne i k (fun e => h (Or.inr e)))]

theorem pt_scale (v : Triple) (a : ℂ) (i j : Fin 3) : pt (a • v) i j = a * pt v i j := by
  unfold pt
  split_ifs <;> simp

theorem ratios_scale (v : Triple) {a : ℂ} (ha : a ≠ 0) : ratios (a • v) = ratios v := by
  funext i j k
  unfold ratios
  split_ifs <;> try rfl
  rw [pt_scale, pt_scale]
  by_cases h : pt v i k = 0
  · simp [h,quot]
  · rw [quot_of_ne (mul_ne_zero ha h),quot_of_ne h,mul_div_mul_left _ _ ha]

def compactCurve (r : ℕ) := Metric.sphere (0:Triple) 1 ∩
  {v : Triple | v.1 ^ r + v.2.1 ^ r = v.2.2 ^ r}

theorem curve_image : IsClosed (ratios '' compactCurve r) := by
  have c : IsCompact (compactCurve r) :=
    (isCompact_sphere _ _).inter_right (isClosed_eq (by fun_prop) (by fun_prop))
  refine (c.image_of_continuousOn (fun v hv =>
    (ratios_continuousAt (r := r) ⟨hv.2,?_⟩).continuousWithinAt)).isClosed
  intro e
  have hv' : dist v 0 = 1 := hv.1
  simp [e] at hv'

theorem represented (x : Stable 3 r) : ∃ v, good r v ∧ ratios v = x.val := by
  have inc : Set.range (Roots.ratio (m := 3) (r := r)) ⊆ ratios '' compactCurve r := by
    rintro _ ⟨u,rfl⟩
    let t : Triple := (u.w 0 1, u.w 1 2, u.w 0 2)
    have nt : t ≠ 0 := fun h => u.ne 0 1 (by decide) (congrArg Prod.fst h)
    let a : ℂ := ↑‖t‖⁻¹
    have na : a ≠ 0 := by simp [a,nt]
    refine ⟨a • t,⟨?_,?_⟩,(ratios_scale t na).trans (ratios_of u)⟩
    · change dist (a • t) 0 = 1
      rw [dist_zero_right,norm_smul]
      simp [a,nt]
    · change (a * u.w 0 1)^r + (a * u.w 1 2)^r = (a * u.w 0 2)^r
      rw [mul_pow,mul_pow,mul_pow,← mul_add,u.add 0 1 2 (by decide) (by decide)]
  obtain ⟨v,⟨hv,he⟩,ev⟩ := closure_minimal inc curve_image x.property
  refine ⟨v,⟨he,fun h => ?_⟩,ev⟩
  simp [h] at hv


/-- Cross-ratio in ordinary coordinates, forgetting every chosen root. -/
def coarse (x : Stable 3 r) : OnePoint ℂ :=
  OnePoint.map (fun z : ℂ => z ^ r) (x.val 0 1 2)

theorem continuous_coarse : Continuous (coarse (r := r)) := by
  refine (OnePoint.continuous_map (f := fun z : ℂ => z ^ r) (by fun_prop) ?_).comp
    (coord_continuous 0 1 2)
  rw [coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact,
    ← tendsto_norm_atTop_iff_cobounded]
  simp_rw [norm_pow]
  exact (tendsto_pow_atTop (NeZero.ne r)).comp tendsto_norm_cobounded_atTop

theorem coarse_value (x : Stable 3 r) {v : Triple} (h : ratios v = x.val) :
    coarse x = quot (v.1 ^ r) (v.2.2 ^ r) := by
  unfold coarse
  rw [← h]
  change OnePoint.map _ (quot v.1 v.2.2) = _
  by_cases hv : v.2.2 = 0
  · simp [hv,quot,zero_pow (NeZero.ne r)]
  · rw [quot_of_ne hv,quot_of_ne (pow_ne_zero r hv),OnePoint.map_some,div_pow]

theorem open_image {a : ℂ} (ha : a ≠ 0) (hb : a ≠ 1) :
    (↑a : OnePoint ℂ) ∈ Set.range (coarse (r := r)) := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq a (NeZero.pos r)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (1-a) (NeZero.pos r)
  have nx : x ≠ 0 := fun e => ha (hx.symm.trans (by rw [e,zero_pow (NeZero.ne r)]))
  have ny : y ≠ 0 := fun e => hb (sub_eq_zero.mp (hy.symm.trans
    (by rw [e,zero_pow (NeZero.ne r)]))).symm
  let w := pt (x,y,1)
  let u : Roots 3 r := {
    w := w
    symm := by intro i j; unfold w pt; simp only [eq_comm (a := j),and_comm (a := j ≠ _)]
    diag := by intro i; simp [w,pt]
    ne := by
      intro i j hn
      fin_cases i <;> fin_cases j <;>
        first | exact nx | exact ny | exact one_ne_zero | exact (hn (by decide)).elim
    add := by
      intro i j k hij hjk
      rcases hij.eq_or_lt with rfl|hij
      · simp [w,pt,zero_pow (NeZero.ne r)]
      rcases hjk.eq_or_lt with rfl|hjk
      · simp [w,pt,zero_pow (NeZero.ne r)]
      obtain ⟨rfl,rfl,rfl⟩ : i = 0 ∧ j = 1 ∧ k = 2 := by omega
      change x^r + y^r = (1:ℂ)^r
      rw [hx,hy,one_pow,add_sub_cancel] }
  refine ⟨u.toStable, ?_⟩
  change ((x / 1) ^ r : ℂ) = (a : OnePoint ℂ)
  rw [div_one,hx]

theorem coarse_onto : Function.Surjective (coarse (r := r)) := by
  have closed : IsClosed (Set.range (coarse (r := r))) := (isCompact_range continuous_coarse).isClosed
  have finite (a : ℂ) : (a : OnePoint ℂ) ∈ Set.range (coarse (r := r)) := by
    have dense := (dense_compl_singleton (0:ℂ)).inter_of_isOpen_left
      (dense_compl_singleton (1:ℂ)) isOpen_compl_singleton
    exact closure_minimal (s := ({0} : Set ℂ)ᶜ ∩ {1}ᶜ)
      (fun _ h => open_image (r := r) h.1 h.2)
      (closed.preimage OnePoint.continuous_coe) (dense a)
  exact fun z => closure_minimal (s := Set.range ((↑) : ℂ → OnePoint ℂ))
    (by rintro _ ⟨a,rfl⟩; exact finite a)
    closed (OnePoint.denseRange_coe (X := ℂ) z)

theorem coarse_quotient : IsQuotientMap (coarse (r := r)) :=
  continuous_coarse.isClosedMap.isQuotientMap continuous_coarse coarse_onto

theorem coarse_pure {g : Disk 3} (hg : g ∈ ordered 3) (x : Stable 3 r) :
    coarse (g • x) = coarse x := by
  have h (i j : Fin 3) (hij : i < j) :
      (((turn r ^ total (windings 3 g).left.toAdd i j : ℂˣ) : ℂ)) ^ r = 1 := by
    rw [turn_zpow, ite_eq_left ((honest_windings g i j hij).mpr (by
      rw [ordered_right hg, inv_one]; exact hij))]
  unfold coarse
  rw [braid_val,moveRatio,ordered_right hg,inv_one]
  simp only [Equiv.Perm.one_apply]
  induction (x.val 0 1 2) using OnePoint.rec with
  | infty => rfl
  | coe z =>
    rw [scale_coe,OnePoint.map_some,OnePoint.map_some,Units.val_mul,Units.val_inv_eq_inv_val,
      mul_pow,mul_pow,inv_pow,h _ _ (by decide),h _ _ (by decide),inv_one,one_mul,one_mul]


/-- Equality in the coarse line allows one common rescaling before
comparing the three roots. This includes the fibre over infinity. -/
theorem same_power {v w : Triple} (hv : good r v) (hw : good r w)
    (e : quot (v.1 ^ r) (v.2.2 ^ r) = quot (w.1 ^ r) (w.2.2 ^ r)) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ i j, (pt v i j)^r = (pt (a • w) i j)^r := by
  suffices ∃ a : ℂ, a ≠ 0 ∧ v.1^r = (a * w.1)^r ∧ v.2.2^r = (a * w.2.2)^r by
    obtain ⟨a,ha,hx,hz⟩ := this
    have hy : v.2.1^r = (a * w.2.1)^r := by
      apply add_left_cancel (a := v.1^r)
      rw [hv.1,hx,hz,mul_pow,mul_pow,mul_pow,← mul_add, hw.1]
    refine ⟨a,ha,fun i j => ?_⟩
    rw [pt_scale]
    unfold pt
    split_ifs <;> first | exact hx | exact hy | exact hz | rw [mul_zero]
  have key : v.2.2 = 0 ↔ w.2.2 = 0 := by
    constructor
    · intro h
      by_contra h'
      rw [quot_of_ne (pow_ne_zero _ h'),h] at e
      simp [quot,zero_pow (NeZero.ne r)] at e
    · intro h
      by_contra h'
      rw [quot_of_ne (pow_ne_zero _ h'),h] at e
      simp [quot,zero_pow (NeZero.ne r)] at e
  by_cases hz : v.2.2 = 0
  · have hx := (faces hv).2.1.resolve_right (not_not.mpr hz)
    have hx' := (faces hw).2.1.resolve_right (not_not.mpr (key.mp hz))
    exact ⟨v.1 / w.1,div_ne_zero hx hx',by rw [div_mul_cancel₀ _ hx'],by rw [hz,key.mp hz,mul_zero]⟩
  · have hz' := key.not.mp hz
    rw [quot_of_ne (pow_ne_zero _ hz),quot_of_ne (pow_ne_zero _ hz'),OnePoint.coe_eq_coe,
      div_eq_div_iff (pow_ne_zero _ hz) (pow_ne_zero _ hz')] at e
    refine ⟨v.2.2 / w.2.2,div_ne_zero hz hz',?_,by rw [div_mul_cancel₀ _ hz']⟩
    rw [mul_pow,div_pow,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ hz'),e,mul_comm]

theorem turns_of_eq {a b : ℂ} (h : a ^ r = b ^ r) :
    ∃ k : ℤ, a = ((turn r ^ (2*k) : ℂˣ) : ℂ) * b := by
  by_cases hb : b = 0
  · rw [hb,zero_pow (NeZero.ne r)] at h
    exact ⟨0,by rw [hb,mul_zero]; exact eq_zero_of_pow_eq_zero h⟩
  have eq : (a / b)^r = 1 := by rw [div_pow,h,div_self (pow_ne_zero _ hb)]
  obtain ⟨k,-,hk⟩ := (Complex.isPrimitiveRoot_exp r (NeZero.ne r)).eq_pow_of_pow_eq_one eq
  have h2 : (((turn r ^ (2:ℤ) : ℂˣ)) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / r) := by
    rw [Units.val_zpow_eq_zpow_val,turn,Units.val_mk0,show (2:ℤ) = ((2:ℕ):ℤ) from rfl,zpow_natCast,
      ← Complex.exp_natCast_mul]
    push_cast
    ring_nf
  exact ⟨k,by rw [zpow_mul,zpow_natCast,Units.val_pow_eq_pow_val,h2,hk,div_mul_cancel₀ _ hb]⟩

theorem pt_symm (v : Triple) (i j : Fin 3) : pt v i j = pt v j i := by
  unfold pt
  simp only [eq_comm (a := j),and_comm (a := j ≠ _)]

theorem root_motion {v w : Triple} (e : ∀ i j, (pt v i j)^r = (pt w i j)^r) :
    ∃ g ∈ ordered 3, ratios v = moveRatio r (windings 3 g) (ratios w) := by
  choose k hk using fun i j => turns_of_eq (e i j)
  obtain ⟨g,hg,wind⟩ := exists_pure k
  let c (i j : Fin 3) := turn r ^ total (windings 3 g).left.toAdd i j
  have action (i j : Fin 3) (h : i ≠ j) : pt v i j = (c i j : ℂ) * pt w i j := by
    rcases lt_or_gt_of_ne h with h|h
    · unfold c
      rw [wind _ _ h,hk i j]
    · unfold c
      rw [total_symm,wind _ _ h,pt_symm v i j,pt_symm w i j,hk j i]
  refine ⟨g,hg,?_⟩
  funext i j l
  rw [moveRatio,ordered_right hg, inv_one]
  change ratios v i j l = Spheres.scale (c i j * (c i l)⁻¹) (ratios w i j l)
  unfold ratios
  split_ifs with h h'
  · rw [scale_coe, mul_zero]
  · subst l
    rw [mul_inv_cancel,Spheres.scale_one]
  · rw [action i j (fun e => h (Or.inl e)),action i l (fun e => h (Or.inr e))]
    by_cases hl : pt w i l = 0
    · simp [hl,quot]
    rw [quot_of_ne hl, quot_of_ne (mul_ne_zero (c i l).ne_zero hl),
      scale_coe,Units.val_mul,Units.val_inv_eq_inv_val, ← div_eq_mul_inv,mul_div_mul_comm]

theorem coarse_fiber {x y : Stable 3 r} (e : coarse x = coarse y) :
    ∃ g ∈ ordered 3, x = g • y := by
  obtain ⟨v,hv,ev⟩ := represented x
  obtain ⟨w,hw,ew⟩ := represented y
  rw [coarse_value x ev,coarse_value y ew] at e
  obtain ⟨a,ha,h⟩ := same_power hv hw e
  obtain ⟨g,hg,eg⟩ := root_motion h
  rw [ratios_scale _ ha,ev,ew] at eg
  exact ⟨g,hg,Subtype.ext eg⟩

end LeanK6.Divisibility.BoundaryRigidity.PowerSumCurve
end
