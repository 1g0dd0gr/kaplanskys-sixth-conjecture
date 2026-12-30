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

public import LeanK6.Rigidity.HarmonicForms.Rotations
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4200
set_option synthInstance.maxSize 4800

namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Metric Set Module
open scoped RealInnerProductSpace ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Rotations
open MeasureTheory

variable {X W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {c : W → X} {r : ℝ}
    (R : Rotations ℝ c r)

def score (d : W) (g : R.G) : W →L[ℝ] ℝ :=
  (innerSL ℝ d).comp (R.turn g).toContinuousLinearEquiv.toContinuousLinearMap

def chamber (d : W) (g : R.G) : Set W :=
  {x | ∀ h, h ≠ g → R.score d h x < R.score d g x}

def good (d : W) : Set W := ⋃ g, R.chamber d g

theorem chamber_open (d : W) (g : R.G) : IsOpen (R.chamber d g) := by
  rw [chamber,ofPred_forall]
  apply isOpen_iInter_of_finite
  intro h
  by_cases e : h = g
  · subst h
    simp
  simp only [e,ne_eq,not_false_eq_true,true_implies]
  exact isOpen_lt (R.score d h).continuous (R.score d g).continuous

theorem chamber_unique {d x : W} {g h : R.G}
    (hx : x ∈ R.chamber d g) (hy : x ∈ R.chamber d h) : g = h := by
  by_contra e
  exact (hx h (Ne.symm e)).not_ge (hy g e).le

theorem chamber_move {d x : W} {g : R.G} (hx : x ∈ R.chamber d g) (a : R.G) :
    R.turn a x ∈ R.chamber d (g * a⁻¹) := by
  intro h e
  have he : h * a ≠ g := fun t => e (eq_mul_inv_of_mul_eq t)
  have m := hx _ he
  change ⟪d, R.turn (h*a) x⟫ < ⟪d, R.turn g x⟫ at m
  change ⟪d, R.turn h (R.turn a x)⟫ < ⟪d, R.turn (g*a⁻¹) (R.turn a x)⟫
  rw [← R.mul,← R.mul,inv_mul_cancel_right]
  exact m

theorem good_move {d x : W} (hx : x ∈ R.good d) (a : R.G) : R.turn a x ∈ R.good d := by
  obtain ⟨g,hg⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨_,R.chamber_move hg a⟩

theorem chamber_inj (d : W) (g : R.G) : InjOn c (R.chamber d g ∩ ball (0 : W) r) := by
  rintro x ⟨hx,k⟩ y ⟨hy,l⟩ e
  obtain ⟨a,rfl⟩ := R.orbit x k y l e
  have h : a = 1 := inv_eq_one.mp (mul_left_cancel
    ((R.chamber_unique (R.chamber_move hx a) hy).trans (mul_one _).symm))
  rw [h,R.unit]

theorem chamber_select {d x : W} {g : R.G} (hx : x ∈ R.chamber d g) (a : R.G) :
    R.turn (a⁻¹ * g) x ∈ R.chamber d a := by
  have h := R.chamber_move hx (a⁻¹ * g)
  rwa [mul_inv_rev,inv_inv,mul_inv_cancel_left] at h

end Rotations

namespace Rotations
open MeasureTheory

variable {X W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {c : W → X} {r : ℝ}
    (R : Rotations ℝ c r)

variable [FiniteDimensional ℝ W]

section
variable [MeasurableSpace W] [BorelSpace W]

theorem avoid_zero (f : W →L[ℝ] ℝ) (h : f ≠ 0) : ∀ᵐ x, f x ≠ 0 := by
  have k : LinearMap.ker f.toLinearMap ≠ ⊤ := fun a => h
    (ContinuousLinearMap.ext fun x => DFunLike.congr_fun (LinearMap.ker_eq_top.mp a) x)
  rw [ae_iff]
  simp only [ne_eq,not_not]
  exact Measure.addHaar_submodule volume _ k

theorem avoid_orthogonal (x : W) (h : x ≠ 0) : ∀ᵐ d, ⟪d,x⟫ ≠ 0 := by
  have z : innerSL ℝ x ≠ 0 := fun e => (inner_self_ne_zero (𝕜:=ℝ)).mpr h (by
    change innerSL ℝ x x = 0
    rw [e]; rfl)
  filter_upwards [avoid_zero (innerSL ℝ x) z] with d hd
  rw [real_inner_comm]
  exact hd

theorem scores : ∀ᵐ d, Function.Injective (R.score d) := by
  suffices ∀ᵐ d, ∀ g h : R.G, g ≠ h → R.score d g ≠ R.score d h by
    filter_upwards [this] with d hd using fun {g h} e => by_contra fun k => hd g h k e
  refine ae_all_iff.mpr fun g => ae_all_iff.mpr fun h => ?_
  by_cases k : g = h
  · exact Eventually.of_forall fun d e => (e k).elim
  obtain ⟨x,hx⟩ : ∃ x, R.turn g x ≠ R.turn h x := by
    by_contra! n
    exact k (R.faithful (LinearIsometryEquiv.ext n))
  filter_upwards [avoid_orthogonal _ (sub_ne_zero.mpr hx)] with d hd
  intro _ e
  rw [inner_sub_right] at hd
  exact hd (sub_eq_zero.mpr (DFunLike.congr_fun e x))

theorem good_ae {d : W} (hd : Function.Injective (R.score d)) : ∀ᵐ x, x ∈ R.good d := by
  have s : ∀ᵐ x, ∀ g h : R.G, g ≠ h → R.score d g x ≠ R.score d h x := by
    refine ae_all_iff.mpr fun g => ae_all_iff.mpr fun h => ?_
    by_cases e : g = h
    · exact Eventually.of_forall fun x t => (t e).elim
    filter_upwards [avoid_zero _ (sub_ne_zero.mpr (hd.ne e))] with x hx
    exact fun _ => sub_ne_zero.mp hx
  filter_upwards [s] with x hx
  obtain ⟨g,_,h⟩ := Finset.univ.exists_max_image (fun g => R.score d g x) Finset.univ_nonempty
  exact mem_iUnion.mpr ⟨g,fun i k => lt_of_le_of_ne (h i (Finset.mem_univ i)) (hx i g k)⟩

end

theorem regularly (a : W) : ∃ d, ∃ᶠ x in 𝓝 a, x ∈ R.good d := by
  let := borel W
  let : BorelSpace W := ⟨rfl⟩
  obtain ⟨d,hd⟩ := R.scores.exists
  refine ⟨d,?_⟩
  intro k
  obtain ⟨U,hU,oU,aU⟩ := _root_.mem_nhds_iff.mp k
  exact (oU.measure_pos volume ⟨a,aU⟩).ne' (measure_mono_null hU (ae_iff.mp (R.good_ae hd)))

end Rotations

end LeanK6.PeriodMaps.Harmonic.Elliptic
end

