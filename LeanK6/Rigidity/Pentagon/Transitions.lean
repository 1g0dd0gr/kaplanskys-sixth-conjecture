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

public import LeanK6.Rigidity.Pentagon.Positive

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Refinement.Inward

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Moduli Moduli.RootCurve
open scoped unitInterval Classical

variable {m r : ℕ} [NeZero r]

def correction (hm : 2 ≤ m) (C : Tree m) (r : ℕ) [NeZero r] : Index m → ℂ
  | .inl none => direction r (C.marking hm none)
  | .inl (some i) => (direction r (C.marking hm (some i)))⁻¹
  | .inr S =>
      if h : S.val ∈ C.vertices then (Tree.axis (Cut.strand S h)).signRoot r else 1

theorem correction_ne (hm : 2 ≤ m) (C : Tree m) (r : ℕ) [NeZero r] (k : Index m) :
    correction hm C r k ≠ 0 := by
  rcases k with (_|i)|S
  · exact direction_ne _
  · exact inv_ne_zero (direction_ne _)
  rw [correction]
  split
  · exact div_ne_zero (Tree.orientation_ne _ _ _) (Tree.orientation_ne _ _ _)
  exact one_ne_zero

variable (hm : 2 ≤ m) {x : Stable m r} {C D E : Tree m}

def smoothing (C : Tree m) (x : Stable m r) (k : Index m) : ℂ :=
  localRoot C x k / correction hm C r k

def transition (C D : Tree m) (x : Stable m r) (k : Index m) : ℂ :=
  (correction hm C r k / correction hm D r k) * rescale hm C D x k

theorem smooth_positive (C : Tree m) {u : Roots m r} (hu : Positive u) (S : Cut m) :
    Pos (smoothing hm C u.toStable (.inr S)) := by
  change Pos (S.sectionRoot C u.toStable / correction hm C r (.inr S))
  rw [Cut.sectionRoot,correction]
  split
  · rename_i h
    let a := Tree.axis (Cut.strand S h)
    have ne : a.signRoot r ≠ 0 := div_ne_zero (Tree.orientation_ne _ _ _) (Tree.orientation_ne _ _ _)
    change Pos ((a.signRoot r * value (((u.w a.i a.j / u.w a.i a.k : ℂ) : OnePoint ℂ))) /
      a.signRoot r)
    rw [mul_div_cancel_left₀ _ ne,value_coe]
    exact (positive hu a.below.ne).div (positive hu a.above.ne)
  exact ⟨1,zero_lt_one,by simp⟩

variable (a : x ∈ C.vicinity) (b : x ∈ D.vicinity)

include a in
theorem smoothing_continuous (k : Index m) :
    ContinuousAt (fun y => smoothing hm C y k) x :=
  (local_continuous a k).div_const _

include a in
theorem smoothing_sign (hx : x ∈ chamber m r) (S : Cut m) :
    0 ≤ (smoothing hm C x (.inr S)).re ∧ (smoothing hm C x (.inr S)).im = 0 :=
  closed ((smoothing_continuous hm a (.inr S)).tendsto.comp
    (tendsto_comap (f := Roots.toStable)))
    ((chamber_frequently hx).mono fun _ h => smooth_positive hm C h S)

include a b

theorem transition_continuous (k : Index m) :
    ContinuousAt (fun y => transition hm C D y k) x :=
  continuousAt_const.mul (rescale_continuous hm a b k)

theorem transition_ne (k : Index m) : transition hm C D x k ≠ 0 :=
  mul_ne_zero (div_ne_zero (correction_ne _ _ _ _) (correction_ne _ _ _ _))
    (rescale_ne hm a b k)

theorem transition_mul (k : Index m) :
    transition hm C D x k * smoothing hm C x k = smoothing hm D x k := by
  rw [transition,smoothing,smoothing,← rescale_section hm a b]
  have h := correction_ne hm C r k
  have g := correction_ne hm D r k
  field_simp

theorem transition_pos (hx : x ∈ chamber m r) (k : Index m) :
    Pos (transition hm C D x k) := by
  rcases k with (_|i)|S
  · exact in_tangent hx ((Distance.marking_at hm (Tree.mem_locus.mpr b) none).same
      (Distance.marking_at hm (Tree.mem_locus.mpr a) none))
  · rw [transition,correction,correction,inv_div_inv]
    exact in_tangent hx ((Distance.marking_at hm (Tree.mem_locus.mpr a) (some i)).same
      (Distance.marking_at hm (Tree.mem_locus.mpr b) (some i)))
  refine Pos.at_limit ((transition_continuous hm a b (.inr S)).tendsto.comp
      (tendsto_comap (f := Roots.toStable)))
    ((chamber_frequently hx).mono fun u hu => ?_) (transition_ne hm a b (.inr S))
  have f := smooth_positive hm C hu S
  have g := smooth_positive hm D hu S
  have eq := (eq_div_iff f.ne).mpr
    (transition_mul hm (smooth_locus C u) (smooth_locus D u) (.inr S))
  change Pos (transition hm C D u.toStable (.inr S))
  rw [eq]
  exact g.div f

theorem transition_unique (hx : x ∈ chamber m r) (k : Index m) :
    ∃! z : ℂ, Pos z ∧ z ^ r =
      (correction hm C r k / correction hm D r k)^r * changeAt hm C D (forget x) k := by
  have pos := transition_pos hm a b hx k
  have e : transition hm C D x k ^ r =
      (correction hm C r k / correction hm D r k)^r * changeAt hm C D (forget x) k := by
    rw [transition,mul_pow,rescale_power hm a b]
  exact ⟨_,⟨pos,e⟩,fun z h => h.1.unique pos (h.2.trans e.symm)⟩

theorem cocycle (c : x ∈ E.vicinity) (k : Index m) :
    transition hm C D x k * transition hm D E x k = transition hm C E x k := by
  rw [transition,transition,transition,mul_mul_mul_comm,div_mul_div_cancel₀ (correction_ne hm D r _),
    rescale_trans hm a b c]

end LeanK6.Divisibility.RootForms.Refinement.Inward
end
