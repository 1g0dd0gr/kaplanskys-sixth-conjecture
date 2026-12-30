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

public import LeanK6.Rigidity.Cohomology.Sphere.RealCuts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.RealCuts
open Set Atlas Atlas.PathClasses Atlas.Punctures Geo.Latitude
open scoped Classical

variable {m : ℕ} (a : Fin m → ℝ) (ord : StrictMono a) (hm : 0<m) (i : Fin m)
  (r : ℝ) (hr : 0<r) (small : ∀ j, j≠i → r < |a j-a i|)

def squeeze (z : ℂ) : ℂ := z/(max 1 ‖z‖:ℝ)

theorem squeeze_norm (z : ℂ) : ‖squeeze z‖ ≤ 1 := by
  rw [squeeze,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (div_le_iff₀ ((zero_lt_one: (0:ℝ)<1).trans_le (le_max_left _ _))).mpr
    (by simpa using! le_max_right (1:ℝ) ‖z‖)

theorem squeeze_ne {z : ℂ} (h : z ≠ 0) : squeeze z ≠ 0 :=
  div_ne_zero h (Complex.ofReal_ne_zero.mpr ((zero_lt_one: (0:ℝ)<1).trans_le
    (le_max_left _ _)).ne')

theorem squeeze_cont : Continuous squeeze := by
  unfold squeeze
  exact continuous_id.div₀ (Complex.continuous_ofReal.comp (continuous_const.max continuous_norm))
    (fun z => Complex.ofReal_ne_zero.mpr ((zero_lt_one: (0:ℝ)<1).trans_le (le_max_left _ _)).ne')

theorem squeeze_re (z : ℂ) : (squeeze z).re = z.re / max 1 ‖z‖ := by
  simp only [squeeze,div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]

theorem squeeze_im (z : ℂ) : (squeeze z).im = z.im / max 1 ‖z‖ := by
  simp only [squeeze,div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,zero_add]

def scalePole (z : ℂ) : ℂ := (a i:ℂ)+(r:ℂ)*squeeze z

theorem scalePole_cont : Continuous (scalePole a i r) :=
  continuous_const.add (continuous_const.mul squeeze_cont)

theorem scalePole_re (z : ℂ) : (scalePole a i r z).re = a i+r*(z.re / max 1 ‖z‖) := by
  simp [scalePole,Complex.mul_re,squeeze_re]

theorem scalePole_im (z : ℂ) : (scalePole a i r z).im = r*(z.im / max 1 ‖z‖) := by
  simp [scalePole,Complex.mul_im,squeeze_im]

include hr small in
theorem scalePole_away (z : Needle) : scalePole a i r z.val ∈ plane a := by
  intro j e
  have eq : (r:ℂ)*squeeze z.val = ((a j-a i:ℝ):ℂ) := by
    rw [Complex.ofReal_sub]
    exact eq_sub_of_add_eq' e
  by_cases h : j=i
  · subst j
    have k := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (squeeze_ne z.property)
    exact k (by simpa using! eq)
  · have bound : ‖(r:ℂ)*squeeze z.val‖ ≤ r := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
      simpa using! mul_le_mul_of_nonneg_left (squeeze_norm z.val) hr.le
    rw [eq,Complex.norm_real,Real.norm_eq_abs] at bound
    exact (small j h).not_ge bound

def place : C(Needle,plane a) where
  toFun z := ⟨scalePole a i r z.val,scalePole_away a i r hr small z⟩
  continuous_toFun := ((scalePole_cont a i r).comp continuous_subtypeVal).subtype_mk _

include hr in
theorem scalePole_near (z : ℂ) : |(scalePole a i r z).re-a i| ≤ r := by
  rw [scalePole_re]
  have h := (Complex.abs_re_le_norm (squeeze z)).trans (squeeze_norm z)
  rw [squeeze_re] at h
  rw [show a i+r*(z.re / max 1 ‖z‖)-a i = r*(z.re / max 1 ‖z‖) by ring,
    abs_mul,abs_of_pos hr]
  simpa using! mul_le_mul_of_nonneg_left h hr.le

include ord small in
theorem near_cut_left (x : ℝ) (h₁ : a i-r ≤ x) (h₂ : x < a i) :
    x ∈ cut a i.castSucc := by
  apply mem_cut.mpr
  constructor
  · intro j jlt
    have ja := ord (show j < i from jlt)
    have h := small j (ne_of_lt jlt ∘ congrArg Fin.val)
    rw [abs_of_neg (sub_neg.mpr ja)] at h
    linarith
  · intro j h
    exact h₂.trans_le (ord.monotone (show i ≤ j from h))

include ord small in
theorem near_cut_right (x : ℝ) (h₁ : x ≤ a i+r) (h₂ : a i < x) :
    x ∈ cut a i.succ := by
  apply mem_cut.mpr
  constructor
  · intro j jlt
    exact (ord.monotone (show j ≤ i by change j.val ≤ i.val; simpa using! Nat.lt_succ_iff.mp jlt)).trans_lt h₂
  · intro j h
    have il : i < j := by
      change i.val < j.val
      simp only [Fin.val_succ] at h
      omega
    have ja := ord il
    have q := small j (ne_of_gt il)
    rw [abs_of_pos (sub_pos.mpr ja)] at q
    linarith

theorem place_left (z : Needle) (h : z ∈ one.U (some ())) :
    place a i r hr small z ∈ (slits a ord hm).U i.castSucc := by
  change (scalePole a i r z.val).im ≠ 0 ∨ (scalePole a i r z.val).re ∈ cut a i.castSucc
  rcases h with nz | lt
  · left
    rw [scalePole_im]
    exact mul_ne_zero hr.ne' (div_ne_zero nz (by positivity))
  · right
    have k := (abs_le.mp (scalePole_near a i r hr z.val)).1
    have neg : z.val.re / max 1 ‖z.val‖ < 0 := div_neg_of_neg_of_pos lt (by positivity)
    apply near_cut_left a ord i r small _ (by linarith)
    rw [scalePole_re]
    linarith [mul_neg_of_pos_of_neg hr neg]

theorem place_right (z : Needle) (h : z ∈ one.U none) :
    place a i r hr small z ∈ (slits a ord hm).U i.succ := by
  change (scalePole a i r z.val).im ≠ 0 ∨ (scalePole a i r z.val).re ∈ cut a i.succ
  rcases h with nz | gt
  · left
    rw [scalePole_im]
    exact mul_ne_zero hr.ne' (div_ne_zero nz (by positivity))
  · right
    have k := (abs_le.mp (scalePole_near a i r hr z.val)).2
    have pos : 0 < z.val.re / max 1 ‖z.val‖ := div_pos gt (by positivity)
    apply near_cut_right a ord i r small _ (by linarith)
    rw [scalePole_re]
    linarith [mul_pos hr pos]


def upperJoined : JoinedIn {z : plane a | 0 < z.val.im} (slits a ord hm).upper (place a i r hr small one.upper) := by
  have cv : Convex ℝ {z : ℂ | 0 < z.im} := convex_halfSpace_gt Complex.imLm.isLinear 0
  have h₁ : ((slits a ord hm).upper.val).im > 0 := by simp [Slits.upper]
  have h₂ : ((place a i r hr small one.upper).val).im > 0 := by
    change 0 < (scalePole a i r Complex.I).im
    rw [scalePole_im,Complex.I_im]
    exact mul_pos hr (div_pos zero_lt_one (by positivity))
  let E := (cv.isPathConnected ⟨_,h₁⟩).joinedIn _ h₁ _ h₂
  exact Slits.in_subtype E
    (fun z hz => ((slits a ord hm).covered z).mpr (Or.inl (ne_of_gt hz)))
    (fun _ h => h)

def lowerJoined : JoinedIn {z : plane a | z.val.im < 0} (slits a ord hm).lower (place a i r hr small one.lower) := by
  have cv : Convex ℝ {z : ℂ | z.im < 0} := convex_halfSpace_lt Complex.imLm.isLinear 0
  have h₁ : ((slits a ord hm).lower.val).im < 0 := by simp [Slits.lower]
  have h₂ : ((place a i r hr small one.lower).val).im < 0 := by
    change (scalePole a i r (-Complex.I)).im < 0
    rw [scalePole_im,Complex.neg_im,Complex.I_im]
    exact mul_neg_of_pos_of_neg hr (div_neg_of_neg_of_pos (neg_lt_zero.mpr zero_lt_one) (by positivity))
  let E := (cv.isPathConnected ⟨_,h₁⟩).joinedIn _ h₁ _ h₂
  exact Slits.in_subtype E
    (fun z hz => ((slits a ord hm).covered z).mpr (Or.inl (ne_of_lt hz)))
    (fun _ h => h)

def upperAccess := (upperJoined a ord hm i r hr small).somePath
def lowerAccess := (lowerJoined a ord hm i r hr small).somePath

theorem upperAccess_region (t : unitInterval) :
    0 < (upperAccess a ord hm i r hr small t).val.im :=
  (upperJoined a ord hm i r hr small).somePath_mem t

theorem lowerAccess_region (t : unitInterval) :
    (lowerAccess a ord hm i r hr small t).val.im < 0 :=
  (lowerJoined a ord hm i r hr small).somePath_mem t

private theorem rectangle_cancel {X : Type} [TopologicalSpace X] {x y z w : X}
    (p : Path x y) (d : Path z w) (l r : Path y w) :
    (((p.trans l).trans d.symm).trans ((p.trans r).trans d.symm).symm).Homotopic
      ((p.trans (l.trans r.symm)).trans p.symm) := by
  rw [Path.trans_symm ((p.trans r)) d.symm, Path.symm_symm, Path.trans_symm p r]
  let A := p.trans l
  let B := r.symm.trans p.symm
  have hd : (d.symm.trans d).Homotopy (Path.refl w) := by
    simpa only [Path.symm_symm] using! (Path.Homotopy.reflTransSymm d.symm).symm
  have h1 : ((A.trans d.symm).trans (d.trans B)).Homotopy (A.trans B) := by
    exact (Path.Homotopy.transAssoc A d.symm (d.trans B)).trans ((Path.Homotopy.refl A).hcomp
      ((Path.Homotopy.transAssoc d.symm d B).symm.trans
        ((hd.hcomp (Path.Homotopy.refl B)).trans
          (Path.Homotopy.reflTrans B))))
  exact ⟨h1.trans ((Path.Homotopy.transAssoc p l B).trans
    (((Path.Homotopy.refl p).hcomp (Path.Homotopy.transAssoc l r.symm p.symm).symm).trans
      (Path.Homotopy.transAssoc p (l.trans r.symm) p.symm).symm))⟩

theorem slit_meridian :
    (slits a ord hm).ring i.succ i.castSucc =
      PathClasses.loop (((upperAccess a ord hm i r hr small).trans
        (Block.ringPath.map (place a i r hr small).continuous)).trans
          (upperAccess a ord hm i r hr small).symm) := by
  let D := slits a ord hm
  let P := place a i r hr small
  let p := upperAccess a ord hm i r hr small
  let d := lowerAccess a ord hm i r hr small
  let l := (door (-1) (neg_ne_zero.mpr one_ne_zero)).map P.continuous
  let u := (door 1 one_ne_zero).map P.continuous
  have hL : Set.range ((p.trans l).trans d.symm) ⊆ D.U i.castSucc := by
    rw [Path.trans_range,Path.trans_range,Path.symm_range]
    refine union_subset (union_subset ?_ ?_) ?_
    · rintro _ ⟨t,rfl⟩
      exact Or.inl (ne_of_gt (upperAccess_region a ord hm i r hr small t))
    · rintro _ ⟨t,rfl⟩
      exact place_left a ord hm i r hr small _ <| door_in (-1) (neg_ne_zero.mpr one_ne_zero)
        (some ()) (by norm_num [rays]) (mem_range_self t)
    · rintro _ ⟨t,rfl⟩
      exact Or.inl (ne_of_lt (lowerAccess_region a ord hm i r hr small t))
  have hR : Set.range ((p.trans u).trans d.symm) ⊆ D.U i.succ := by
    rw [Path.trans_range,Path.trans_range,Path.symm_range]
    refine union_subset (union_subset ?_ ?_) ?_
    · rintro _ ⟨t,rfl⟩
      exact Or.inl (ne_of_gt (upperAccess_region a ord hm i r hr small t))
    · rintro _ ⟨t,rfl⟩
      exact place_right a ord hm i r hr small _ <| door_in 1 one_ne_zero none
        (by norm_num [rays]) (mem_range_self t)
    · rintro _ ⟨t,rfl⟩
      exact Or.inl (ne_of_lt (lowerAccess_region a ord hm i r hr small t))
  obtain ⟨ql⟩ := D.simple _ _ _ (D.channel_image i.castSucc) hL
  obtain ⟨qr⟩ := D.simple _ _ _ (D.channel_image i.succ) hR
  have hτ := ql.hcomp qr.symm₂
  rw [Slits.ring]
  trans PathClasses.loop (((p.trans l).trans d.symm).trans ((p.trans u).trans d.symm).symm)
  · exact PathClasses.hom hτ
  · obtain ⟨Q⟩ := rectangle_cancel p d l u
    rw [PathClasses.hom Q]
    congr 1
    rw [Block.ringPath,Path.map_trans,Path.map_symm]


end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.RealCuts
