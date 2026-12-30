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

public import Mathlib.Tactic.LinearCombination
public import LeanK6.Rigidity.Cohomology.Sphere.GaugeDetails

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Geo.Latitude Rotate
open scoped Classical

variable {n : ℕ} (f : F n) (i : Fin (n+2)) (e : ℂ)
  (hn : e ≠ 0) (far : ∀ j,j≠i → 2*‖e‖ < ‖f.1.val j-f.1.val i‖)
  (a : ℂ) (b : Needle)

def frozenDen (s : unitInterval) (u : Circle) (j : Fin (n+2)) : ℂ :=
  if j=i then -e*u.val else f.1.val j-f.1.val i-((1-s.val:ℝ):ℂ)*e*u.val

theorem frozenDen_mark (s : unitInterval) (u : Circle) :
    ‖frozenDen f i e s u i‖ = ‖e‖ := by
  rw [frozenDen,ite_eq_left rfl,norm_mul,norm_neg,Circle.norm_coe,mul_one]

include far in
theorem frozenDen_off (s : unitInterval) (u : Circle) (j : Fin (n+2)) (h : j≠i) :
    ‖e‖ < ‖frozenDen f i e s u j‖ := by
  let w := ((1-s.val:ℝ):ℂ)*e*u.val
  have hw : ‖w‖ ≤ ‖e‖ := by
    change ‖((1-s.val:ℝ):ℂ)*e*u.val‖ ≤ ‖e‖
    rw [norm_mul,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr s.property.2)]
    nlinarith [s.property.1,norm_nonneg e,mul_nonneg s.property.1 (norm_nonneg e)]
  have tr := norm_sub_le (f.1.val j-f.1.val i - w) (-w)
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at tr
  rw [frozenDen,ite_eq_right h]
  change ‖e‖ < ‖f.1.val j-f.1.val i-w‖
  linarith [far j h]

include hn far in
theorem frozenDen_ne (s : unitInterval) (u : Circle) (j : Fin (n+2)) :
    frozenDen f i e s u j ≠ 0 := by
  by_cases h : j=i
  · subst j
    exact norm_ne_zero_iff.mp (by rw [frozenDen_mark]; exact norm_ne_zero_iff.mpr hn)
  · exact norm_pos_iff.mp ((norm_nonneg _).trans_lt (frozenDen_off f i e far s u j h))

include far in
theorem frozenDen_injective (s : unitInterval) (u : Circle) :
    Function.Injective (frozenDen f i e s u) := by
  intro j k q
  by_cases j₀ : j=i <;> by_cases k₀ : k=i
  · exact j₀.trans k₀.symm
  · subst j
    have h := frozenDen_off f i e far s u k k₀
    rw [←q,frozenDen_mark] at h
    exact (lt_irrefl _ h).elim
  · subst k
    have h := frozenDen_off f i e far s u j j₀
    rw [q,frozenDen_mark] at h
    exact (lt_irrefl _ h).elim
  · simp only [frozenDen,ite_eq_right j₀,ite_eq_right k₀] at q
    exact f.1.property.1 (sub_left_inj.mp (sub_left_inj.mp q))

theorem frozenDen_cont (j : Fin (n+2)) :
    Continuous (fun w : unitInterval × Circle => frozenDen f i e w.1 w.2 j) := by
  by_cases h : j=i
  · simp only [frozenDen,ite_eq_left h]
    exact continuous_const.mul (continuous_subtypeVal.comp continuous_snd)
  · simp only [frozenDen,ite_eq_right h]
    fun_prop

def frozenPoint (s : unitInterval) (u : Circle) : Fin (n+3) → ℂ :=
  Fin.cases a (fun j => a+b.val/frozenDen f i e s u j)

include hn far in
theorem frozenPoint_injective (s : unitInterval) (u : Circle) :
    Function.Injective (frozenPoint f i e a b s u) := by
  intro j k q
  let v := frozenDen f i e s u
  have nv (j) := frozenDen_ne f i e hn far s u j
  have dv (j) := div_ne_zero b.property (nv j)
  induction j using Fin.cases with
  | zero =>
    induction k using Fin.cases with
    | zero => rfl
    | succ k =>
      change a=a+b.val/v k at q
      exact (dv k (by linear_combination -q)).elim
  | succ j =>
    induction k using Fin.cases with
    | zero =>
      change a+b.val/v j=a at q
      exact (dv j (by linear_combination q)).elim
    | succ k =>
      change a+b.val/v j=a+b.val/v k at q
      have p := add_left_cancel q
      rw [div_eq_div_iff (nv j) (nv k)] at p
      exact congrArg Fin.succ ((frozenDen_injective f i e far s u (mul_left_cancel₀ b.property p).symm))

def frozen : C(unitInterval × Circle, Conf (n+3)) :=
  ⟨fun w => ⟨frozenPoint f i e a b w.1 w.2,frozenPoint_injective f i e hn far a b w.1 w.2⟩,by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    induction j using Fin.cases with
    | zero => exact continuous_const
    | succ j => exact continuous_const.add (continuous_const.div₀ (frozenDen_cont f i e j)
        (fun w => frozenDen_ne f i e hn far w.1 w.2 j))⟩

theorem frozen_atStart (u : Circle) (j : Fin (n+2)) :
    frozenDen f i e 0 u j = f.1.val j - (f.1.val i+e*u.val) := by
  by_cases h : j=i
  · subst j; simp [frozenDen]
  · simp [frozenDen,h]; ring

theorem frozen_end_off (u : Circle) (j : Fin (n+2)) (h:j≠i) :
    frozenDen f i e 1 u j = f.1.val j-f.1.val i := by simp [frozenDen,h]

theorem frozen_end_mark (u : Circle) :
    (frozen f i e hn far a b (1,u)).val i.succ = a + (u⁻¹:Circle).val * (-b.val/e) := by
  change a+b.val/frozenDen f i e 1 u i = _
  rw [frozenDen,ite_eq_left rfl,Circle.coe_inv]
  field_simp [hn,u.coe_ne_zero]
  <;> ring


def frozenBase : Conf (n+3) := frozen f i e hn far a b (1,1)

theorem frozenBase_mark :
    (frozenBase f i e hn far a b).val i.succ - a = -b.val/e := by
  change (frozen f i e hn far a b (1,1)).val i.succ-a = _
  rw [frozen_end_mark]
  simp

theorem frozenBase_off (j : Fin (n+2)) (h : j≠i) :
    (frozenBase f i e hn far a b).val j.succ - a =
      b.val/(f.1.val j-f.1.val i) := by
  change a+b.val/frozenDen f i e 1 1 j-a = _
  rw [add_sub_cancel_left,frozen_end_off f i e 1 j h]

def freezeInside : Finset (Fin (n+3)) := Finset.univ.erase i.succ

def freezeRadius : ℝ := ‖b.val‖/(2*‖e‖)

include hn in
theorem freezeRadius_pos : 0 < freezeRadius e b :=
  div_pos (norm_pos_iff.mpr b.property) (mul_pos (by norm_num) (norm_pos_iff.mpr hn))

def frozenCell : Cell (regions (freezeInside i) a (freezeRadius e b)) := by
  apply cellOfBounds (freezeInside i) a (freezeRadius e b) (frozenBase f i e hn far a b)
  · intro j hj
    have h : j≠i.succ := (Finset.mem_erase.mp hj).1
    induction j using Fin.cases with
    | zero =>
      change ‖a-a‖ < _
      simpa using! freezeRadius_pos e hn b
    | succ j =>
      have e' : j≠i := fun z => h (congrArg Fin.succ z)
      rw [frozenBase_off f i e hn far a b j e',norm_div]
      exact div_lt_div_of_pos_left (norm_pos_iff.mpr b.property)
        (mul_pos (by norm_num) (norm_pos_iff.mpr hn)) (far j e')
  · intro j hj
    have h : j=i.succ := by simpa [freezeInside] using! hj
    subst j
    rw [frozenBase_mark,norm_div,norm_neg]
    apply div_lt_div_of_pos_left (norm_pos_iff.mpr b.property) (norm_pos_iff.mpr hn)
    nlinarith [norm_pos_iff.mpr hn]

def frozenLoop : Path (frozenBase f i e hn far a b) (frozenBase f i e hn far a b) :=
  positiveCircle.map (frozen f i e hn far a b |>.comp
    ⟨fun u => ((1:unitInterval),u),continuous_const.prodMk continuous_id⟩).continuous

theorem frozenLoop_eq : frozenLoop f i e hn far a b =
    mixedLoop (freezeInside i) a (frozenCell f i e hn far a b) positiveCircle := by
  apply Path.ext
  funext t
  apply Subtype.ext
  funext j
  rw [mixedLoop_val]
  by_cases h : j=i.succ
  · subst j
    simp only [freezeInside,Finset.mem_erase,ne_eq,not_true_eq_false,false_and,ite_false]
    change (frozen f i e hn far a b (1,positiveCircle t)).val i.succ =
      a + ((positiveCircle t)⁻¹).val * ((frozenBase f i e hn far a b).val i.succ-a)
    rw [frozen_end_mark,frozenBase_mark]
  · have h' : j∈freezeInside i := by simp [freezeInside,h]
    rw [ite_eq_left h']
    induction j using Fin.cases with
    | zero => rfl
    | succ j =>
      change a+b.val/frozenDen f i e 1 (positiveCircle t) j =
        a+b.val/frozenDen f i e 1 1 j
      have e' : j≠i := fun z => h (congrArg Fin.succ z)
      rw [frozen_end_off f i e _ j e',frozen_end_off f i e _ j e']

theorem frozen_split :
    ∃ R>0, ∃ y : Cell (regions (Finset.univ : Finset (Fin (n+3))) a R),
      ∃ hy : y.val = frozenBase f i e hn far a b,
        (frozenLoop f i e hn far a b).Homotopic
          (((rigid Finset.univ a y).symm.cast hy.symm hy.symm).trans
            (rigid (freezeInside i) a (frozenCell f i e hn far a b))) := by
  obtain ⟨R,hr,y,hy⟩ := wholePlane_cell a (frozenBase f i e hn far a b)
  exact ⟨R,hr,y,hy,(frozenLoop_eq f i e hn far a b) ▸
    mixedLoop_split (freezeInside i) a (frozenCell f i e hn far a b) y hy⟩


end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart



noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Set Atlas Atlas.PathClasses Atlas.Punctures Geo.Latitude Geo.Petal
open scoped unitInterval

def halfUnit (left : Bool) (t : I) : ℂ :=
  Complex.I * Complex.exp ((((if left then 1 else -1 : ℝ) * Real.pi * t.val : ℝ):ℂ) * Complex.I)

theorem halfUnit_ne (left : Bool) (t : I) : halfUnit left t ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)

def halfPath (left : Bool) : Path one.upper one.lower where
  toFun t := ⟨halfUnit left t,halfUnit_ne left t⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold halfUnit
    fun_prop
  source' := Subtype.ext (by simp [halfUnit,Slits.upper])
  target' := Subtype.ext (by
    cases left <;> simp [halfUnit,Slits.lower,Complex.exp_pi_mul_I,Complex.exp_neg,mul_neg_one])

theorem halfPath_cover (b : Bool) :
    Set.range (halfPath b) ⊆ one.U (if b then some () else none) := by
  rintro _ ⟨t,rfl⟩
  let θ : ℝ := Real.pi * t.val
  have hθ : θ ∈ Icc 0 Real.pi := ⟨mul_nonneg Real.pi_pos.le t.property.1,
    by simpa [θ] using! mul_le_mul_of_nonneg_left t.property.2 Real.pi_pos.le⟩
  have im (b : Bool) : (halfUnit b t).im = Real.cos θ := by
    unfold halfUnit
    rw [Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,Complex.exp_ofReal_mul_I_re]
    cases b <;> simp [θ]
  by_cases z : (halfUnit b t).im = 0
  · have cc : Real.cos θ = Real.cos (Real.pi/2) := by rw [Real.cos_pi_div_two,←im b,z]
    have hπ : Real.pi/2 ∈ Icc 0 Real.pi := ⟨by positivity,by linarith [Real.pi_pos]⟩
    have ht := Real.strictAntiOn_cos.injOn hθ hπ cc
    have re (b : Bool) : (halfUnit b t).re = -(Real.sin ((if b then 1 else -1 : ℝ)*θ)) := by
      simp [halfUnit,θ,Complex.mul_re,Complex.exp_ofReal_mul_I_im,mul_assoc]
    right
    change (halfUnit b t).re ∈ rays (if b then some () else none)
    cases b <;> simp [Punctures.rays,re,ht,Real.sin_pi_div_two]
  · exact Or.inl z

def expAtI : Path one.upper one.upper where
  toFun t := ⟨Complex.I * Pulse.unit t,mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)⟩
  continuous_toFun := (continuous_const.mul Pulse.unit_cont).subtype_mk _
  source' := Subtype.ext (by simp [Slits.upper])
  target' := Subtype.ext (by simp [Slits.upper])

theorem half_paths_exp : (halfPath true).trans (halfPath false).symm = expAtI := by
  apply Path.ext
  funext t
  apply Subtype.ext
  rw [Path.trans_apply]
  split
  · change halfUnit true _ = Complex.I * Pulse.unit t
    unfold halfUnit Pulse.unit Pulse.arg
    congr 2
    simp only [ite_true]
    push_cast
    ring
  · change halfUnit false _ = Complex.I * Pulse.unit t
    unfold halfUnit Pulse.unit Pulse.arg
    have e : (-1:ℝ)*Real.pi*(1-(2*t.val-1)) = 2*Real.pi*t.val-2*Real.pi := by ring
    change Complex.I * Complex.exp ((((-1:ℝ)*Real.pi*(1-(2*t.val-1)):ℝ):ℂ)*Complex.I) = _
    rw [e,Complex.ofReal_sub,sub_mul,Complex.exp_sub]
    norm_num [Complex.exp_two_pi_mul_I,Pulse.unit,Pulse.arg]

theorem expAtI_positive : expAtI.Homotopic Block.ringPath := by
  obtain ⟨L⟩ := one.simple (some ()) _ _ (halfPath_cover true)
    (door_in (-1) (neg_ne_zero.mpr one_ne_zero) _ (by norm_num [Punctures.rays]))
  obtain ⟨R⟩ := one.simple none _ _ (halfPath_cover false)
    (door_in 1 one_ne_zero _ (by norm_num [Punctures.rays]))
  rw [←half_paths_exp,Block.ringPath]
  exact ⟨L.hcomp R.symm₂⟩

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.RealCuts
open Set Atlas Atlas.PathClasses Atlas.Punctures Geo.Latitude Geo.Petal
open scoped unitInterval
variable {m : ℕ} (a : Fin m → ℝ) (ord : StrictMono a) (hm : 0<m) (i : Fin m)
  (r : ℝ) (hr : 0<r) (small : ∀ j, j≠i → r < |a j-a i|)

abbrev expMeridian : Path (place a i r hr small one.upper) (place a i r hr small one.upper) :=
  expAtI.map (place a i r hr small).continuous

theorem expMeridian_value (t : I) :
    (expMeridian a i r hr small t).val = (a i:ℂ)+((r:ℂ)*Complex.I)*Pulse.unit t := by
  change scalePole a i r (Complex.I*Pulse.unit t) = _
  have u : ‖Complex.I*Pulse.unit t‖ = 1 := by rw [norm_mul,Complex.norm_I,Pulse.unit_norm,one_mul]
  rw [scalePole,squeeze_unit u]
  ring

theorem slit_exp_meridian :
    (slits a ord hm).ring i.succ i.castSucc =
      PathClasses.loop (((upperAccess a ord hm i r hr small).trans
        (expMeridian a i r hr small)).trans (upperAccess a ord hm i r hr small).symm) := by
  rw [slit_meridian a ord hm i r hr small]
  apply Eq.symm
  obtain ⟨H⟩ := expAtI_positive
  apply PathClasses.hom
  have T := H.map (place a i r hr small)
  exact ((Path.Homotopy.refl _).hcomp T).hcomp (Path.Homotopy.refl _)

theorem generated_exp_meridians (radius : Fin m → ℝ) (pos : ∀i,0<radius i)
    (near : ∀ i j, j≠i → radius i < |a j-a i|) :
    Subgroup.closure (Set.range (fun i => PathClasses.loop
      (((upperAccess a ord hm i (radius i) (pos i) (near i)).trans
        (expMeridian a i (radius i) (pos i) (near i))).trans
          (upperAccess a ord hm i (radius i) (pos i) (near i)).symm))) = ⊤ := by
  simp_rw [← slit_exp_meridian a ord hm]
  have h := generated_round_meridians a ord hm radius pos near
  simpa only [← slit_round_meridian a ord hm] using! h

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.RealCuts
