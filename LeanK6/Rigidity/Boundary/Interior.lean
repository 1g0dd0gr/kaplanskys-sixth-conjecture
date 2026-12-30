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

public import LeanK6.Rigidity.Boundary.Edge
public import LeanK6.ColoredSpheres.Cabling.Corners
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace LeanK6.Divisibility.BoundaryRigidity.RealLift
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Topology Filter
open PowerSumCurve
open scoped unitInterval

open Pentagon Harmonic.RealChambers

variable {r : ℕ} [NeZero r]

/-- The five disks in planar order are a,b,c,d,e. In the disk model the
outside mark is d. The fractional linear change z ↦ (1-v)/(1-z) sends
(e,a,b,c,d) to (0,1-v,b,1,∞), with b=(1-v)/(1-u) on the interior. The
other ratio a=u/v resolves the remaining triple collision. -/
def data (r : ℕ) (p : Point) : Quad :=
  (coord r (1-u p),coord r (1-v p),coord r (b p),coord r (a p*b p))

omit [NeZero r] in
theorem data_continuous : Continuous (data r) := by
  obtain ⟨cu,cv,ca,cb⟩ := continuous_chart
  exact (coord_continuous.comp (continuous_const.sub cu)).prodMk
    ((coord_continuous.comp (continuous_const.sub cv)).prodMk
      ((coord_continuous.comp cb).prodMk (coord_continuous.comp (ca.mul cb))))

theorem general_ratio {m : ℕ} (x : {x : Fin m → ℝ // StrictMono x}) (i j k : Fin m)
    (hi : i < j) (hj : j < k) :
    (realRoots r x).ratio i j k = coord r ((x.val j-x.val i)/(x.val k-x.val i)) := by
  change (( (realRoots r x).w i j / (realRoots r x).w i k : ℂ) : OnePoint ℂ) = _
  rw [realRoots_w,realRoots_w,abs_of_pos (sub_pos.mpr (x.property hi)),
    abs_of_pos (sub_pos.mpr (x.property (hi.trans hj))),coord,
    root_div (sub_nonneg.mpr (x.property hi).le) (sub_nonneg.mpr (x.property (hi.trans hj)).le)]
  rfl

theorem interior (p : Point) (hu : 0 < u p) (hv : u p < v p) (hw : v p < 1) :
    ∃ x : {x : Fin 4 → ℝ // StrictMono x},
      x.val = ![0,1-v p,b p,1] ∧ four (realRoots r x).ratio = data r p := by
  obtain ⟨e,f⟩ := incidence p
  obtain ⟨ha,bb,bs⟩ := FractionalLinear.five hu hv hw f
  have bp := ha.trans bb
  have mo : StrictMono (![0,1-v p,b p,1] : Fin 4 → ℝ) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    · exact ha
    · exact bb
    · exact bs
  let x : {x : Fin 4 → ℝ // StrictMono x} := ⟨_,mo⟩
  refine ⟨x,rfl,?_⟩
  unfold four data
  rw [general_ratio _ _ _ _ (by decide) (by decide),general_ratio _ _ _ _ (by decide) (by decide),
    general_ratio _ _ _ _ (by decide) (by decide),general_ratio _ _ _ _ (by decide) (by decide)]
  have h₁ : x.val 0 = 0 := rfl
  have h₂ : x.val 1 = 1-v p := rfl
  have h₃ : x.val 2 = b p := rfl
  have h₄ : x.val 3 = 1 := rfl
  have ab : (b p - (1-v p))/(1-(1-v p)) = a p*b p := by
    rw [sub_sub_cancel]
    have e' : b p - (1-v p) = v p * (a p*b p) := by
      rw [f,e]
      ring
    rw [e',mul_div_cancel_left₀ _ (hu.trans hv).ne']
  simp only [h₁,h₂,h₃,h₄,sub_zero,div_one,ab]
  rw [f,mul_div_cancel_left₀ _ bp.ne']

def center : Point := ⟨(1,1),by norm_num [poly]⟩

theorem inward (p : Point) (t : I) (ht : 0 < t) :
    let q := Pentagon.edge p center t
    0 < u q ∧ u q < v q ∧ v q < 1 := by
  intro q
  have eqX : X q = (1-(t:ℝ))*X p + t := by
    rw [show X q = _ from X_edge p center t,show X center = 1 from rfl,mul_one]
  have eqY : Y q = (1-(t:ℝ))*Y p + t := by
    rw [show Y q = _ from Y_edge p center t,show Y center = 1 from rfl,mul_one]
  obtain ⟨hx,hy,hz,hl,hr⟩ := nonneg p
  have h₁ : 0 < (t:ℝ) := ht
  have h₂ := sub_nonneg.mpr t.property.2
  have x : 0 < X q := by rw [eqX]; exact add_pos_of_nonneg_of_pos (mul_nonneg h₂ hx) h₁
  have y : 0 < Y q := by rw [eqY]; exact add_pos_of_nonneg_of_pos (mul_nonneg h₂ hy) h₁
  have z : 0 < Z q := by
    rw [Z,eqX,eqY]
    unfold Z at hz
    linarith [mul_nonneg h₂ hz]
  have lq : 0 < l q := by
    rw [l,eqX]
    unfold l at hl
    linarith [mul_nonneg h₂ hl]
  have rq : 0 < Pentagon.r q := by
    rw [Pentagon.r,eqY]
    unfold Pentagon.r at hr
    linarith [mul_nonneg h₂ hr]
  exact ⟨div_pos (mul_pos x rq) (D_pos q),
    div_lt_div_of_pos_right (lt_add_of_pos_right _ (mul_pos (mul_pos z lq) rq)) (D_pos q),
    (div_lt_one (D_pos q)).mpr (lt_add_of_pos_right _ (mul_pos y lq))⟩

/-- The compact chamber contains the limit from the interior at every
point of the pentagon, simultaneously in all the triple coordinates. -/
theorem attained (p : Point) : data r p ∈ Set.range (sorted r) := by
  let q := Pentagon.edge p center
  have cl := (sorted_embedding (r:=r)).isClosed_range.preimage
    ((data_continuous (r:=r)).comp q.continuous)
  have sub : Set.Ioc (0:I) 1 ⊆ (data r ∘ q) ⁻¹' Set.range (sorted r) := by
    intro t ht
    obtain ⟨a,b,c⟩ := inward p t ht.1
    obtain ⟨x,_,e⟩ := interior (r:=r) (q t) a b c
    exact ⟨⟨_,(realRoots_positive x).chamber⟩,e⟩
  have h := cl.closure_subset_iff.mpr sub
  rw [closure_Ioc zero_ne_one] at h
  have h₀ : data r (q 0) ∈ Set.range (sorted r) := h (Set.left_mem_Icc.mpr zero_le_one)
  rwa [q.source] at h₀

def stable (r : ℕ) [NeZero r] (p : Point) : Closed r := (attained (r:=r) p).choose

theorem stable_data (p : Point) : four (stable r p).val.val = data r p :=
  (attained (r:=r) p).choose_spec

theorem stable_continuous : Continuous (stable r) := by
  apply (sorted_embedding (r:=r)).isEmbedding.continuous_iff.mpr
  rw [show (sorted r ∘ stable r) = data r from funext fun p => stable_data p]
  exact data_continuous

/-- A lift to the labelled cover with the inward positive roots. -/
def fill (r : ℕ) [NeZero r] (p : Point) : Labelled 4 r :=
  lifted (stable r p).val

theorem fill_continuous : Continuous (fill r) :=
  lifted_continuousOn.comp_continuous (continuous_subtypeVal.comp stable_continuous)
    (fun p => (stable r p).property)

theorem fill_eq (p : Point) (y : Stable 4 r) (hy : y ∈ chamber 4 r)
    (he : four y.val = data r p) : fill r p = lifted y :=
  congrArg lifted (four_inj (stable r p).property hy ((stable_data p).trans he.symm))

end LeanK6.Divisibility.BoundaryRigidity.RealLift
end
