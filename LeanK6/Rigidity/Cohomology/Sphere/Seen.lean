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

public import LeanK6.Rigidity.Cohomology.Extension.Edge
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Shrinking meridians in punctured charts and changing their base paths. -/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Edge

open Set Atlas
open scoped unitInterval

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem join_stems {o x y : X} (q : Path o x) (p : Path x y) (γ : Path y y) :
    PathClasses.loop (((q.trans p).trans γ).trans (q.trans p).symm) =
      PathClasses.loop ((q.trans ((p.trans γ).trans p.symm)).trans q.symm) := by
  rw [Path.trans_symm]
  apply PathClasses.hom
  exact (Path.Homotopy.transAssoc ((q.trans p).trans γ) p.symm q.symm).symm.trans
    ((((Path.Homotopy.transAssoc q p γ).hcomp (Path.Homotopy.refl p.symm)).trans
      (Path.Homotopy.transAssoc q (p.trans γ) p.symm)).hcomp (Path.Homotopy.refl q.symm))

/-- A conjugation changes only the path to the small loop. -/
theorem conjugate_stem {o x : X} (q : Path o x) (γ : Path x x) {g : FundamentalGroup X o}
    (h : IsConj (PathClasses.loop ((q.trans γ).trans q.symm)) g) :
    ∃ p : Path o x, PathClasses.loop ((p.trans γ).trans p.symm) = g := by
  obtain ⟨k, hk⟩ := isConj_iff.mp h
  obtain ⟨p, rfl⟩ := PathClasses.onto k
  refine ⟨p.symm.trans q, ?_⟩
  rw [join_stems, PathClasses.trans, PathClasses.trans, PathClasses.symm, PathClasses.symm, inv_inv, ← mul_assoc]
  exact hk

/-- The same centers witness all conjugates of the specified peripheral classes. -/
theorem Seen.conjugates {j : C(X, Y)} {o : X} {s : Set (FundamentalGroup X o)}
    (hs : Seen j o s) : Seen j o (Group.conjugatesOfSet s) := by
  intro g hg
  obtain ⟨a, ha, e⟩ := Group.mem_conjugatesOfSet_iff.mp hg
  obtain ⟨y, h⟩ := hs a ha
  refine ⟨y, fun O ho hy => ?_⟩
  obtain ⟨l, hl, x, q, γ, hγ, f⟩ := h O ho hy
  obtain ⟨p, hp⟩ := conjugate_stem q γ (g := g ^ l) (by rw [f]; exact e.pow l)
  exact ⟨l, hl, x, p, γ, hγ, hp⟩

private theorem along {T : Type*} [TopologicalSpace T] {a b : T} {x : X}
    (l : Path a b) (u : T → Path x x) (hu : Continuous (fun t : T × I => u t.1 t.2)) :
    PathClasses.loop (u a) = PathClasses.loop (u b) := by
  apply PathClasses.hom
  exact {
    toFun := fun t => u (l t.1) t.2
    continuous_toFun := hu.comp (l.continuous.prodMap continuous_id)
    map_zero_left := by intro t; change u (l 0) t = u a t; rw [l.source]
    map_one_left := by intro t; change u (l 1) t = u b t; rw [l.target]
    prop' := by
      intro r t ht
      rcases ht with ht | ht
      · rw [ht]; simp
      · rw [Set.mem_singleton_iff] at ht
        rw [ht]; simp
  }

private def radiusPath {D : Set ℝ} (hD : Convex ℝ D) (a b : D) : Path a b where
  toFun t := ⟨Path.segment a.val b.val t, hD.segment_subset a.property b.property
    (by rw [← Path.range_segment]; exact ⟨t, rfl⟩)⟩
  continuous_toFun := by fun_prop
  source' := by apply Subtype.ext; simp
  target' := by apply Subtype.ext; simp

/-- Slide the base of a continuous family of loops along a straight segment
of radii, appending the same segment to the old base path. -/
private theorem slide {D : Set ℝ} (hD : Convex ℝ D) (a b : D) {o : X}
    (x : D → X) (hx : Continuous x) (γ : ∀ t, Path (x t) (x t))
    (hc : Continuous (fun t : D × I => γ t.1 t.2)) (q : Path o (x a)) :
    ∃ p : Path o (x b), PathClasses.loop ((p.trans (γ b)).trans p.symm) =
      PathClasses.loop ((q.trans (γ a)).trans q.symm) := by
  let p : ∀ t, Path (x a) (x t) := fun t => (radiusPath hD a t).map hx
  have hp : Continuous (fun t : D × I => p t.1 t.2) := by
    apply hx.comp (f := fun t : D × I => radiusPath hD a t.1 t.2)
    unfold radiusPath
    simp only [Path.coe_mk_mk, Path.segment_apply, AffineMap.lineMap_apply_module]
    fun_prop
  have h0 : p a = Path.refl (x a) := by
    apply Path.ext
    funext t
    change x (radiusPath hD a a t) = x a
    congr 1
    apply Subtype.ext
    exact congrArg (fun l : Path a.val a.val => l t) (Path.segment_same a.val)
  let r : ∀ t, Path o (x t) := fun t => q.trans (p t)
  have hr : Continuous (fun t : D × I => r t.1 t.2) :=
    Path.trans_continuous_family (a := fun _ => o) (b := fun _ => x a) (c := x)
      (fun _ => q) (q.continuous.comp continuous_snd) p hp
  let u : D → Path o o := fun t => ((r t).trans (γ t)).trans (r t).symm
  have hu : Continuous (fun t : D × I => u t.1 t.2) :=
    Path.trans_continuous_family (a := fun _ => o) (b := x) (c := fun _ => o)
      (fun t => (r t).trans (γ t))
      (Path.trans_continuous_family (a := fun _ => o) (b := x) (c := x) r hr γ hc)
      (fun t => (r t).symm) (Path.symm_continuous_family (a := fun _ => o) (b := x) r hr)
  refine ⟨r b, (along (radiusPath hD a b) u hu).symm.trans ?_⟩
  dsimp only [u, r]
  rw [h0]
  let H := Path.Homotopy.transRefl q
  exact PathClasses.hom ((H.hcomp (Path.Homotopy.refl (γ a))).hcomp H.symm₂)

/-- The open disk about zero. -/
abbrev Disk (R : ℝ) := {z : ℂ // ‖z‖ < R}

/-- The same disk with its center removed. -/
abbrev PuncturedDisk (R : ℝ) := {z : ℂ // z ≠ 0 ∧ ‖z‖ < R}

/-- The starting point on the positive real axis. -/
def diskPoint {r R : ℝ} (hr : 0 < r) (hR : r < R) : PuncturedDisk R :=
  ⟨r, Complex.ofReal_ne_zero.mpr hr.ne', by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact hR⟩

/-- A counterclockwise turn at radius `r`, based at `diskPoint hr hR`. -/
def diskCircle {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    Path (diskPoint hr hR) (diskPoint hr hR) where
  toFun t := ⟨circleMap 0 r ((t : ℝ) * (2 * Real.pi)), circleMap_ne_center hr.ne',
    by rw [norm_circleMap_zero, abs_of_pos hr]; exact hR⟩
  continuous_toFun := by unfold circleMap; fun_prop
  source' := by apply Subtype.ext; simp [circleMap, diskPoint]
  target' := by apply Subtype.ext; simp [circleMap, diskPoint, Complex.exp_two_pi_mul_I]

/-- A meridian of any positive radius strictly inside an open chart suffices.
The center and the positive exponent are independent of the neighborhood. -/
theorem seen_of_disks (j : C(X, Y)) (o : X) (s : Set (FundamentalGroup X o))
    (h : ∀ g ∈ s, ∃ l : ℕ, 0 < l ∧
      ∃ (R r : ℝ) (hr : 0 < r) (hR : r < R)
        (F : C(PuncturedDisk R, X)) (U : C(Disk R, Y)),
        (∀ z, j (F z) = U ⟨z.val, z.property.2⟩) ∧
        ∃ q : Path o (F (diskPoint hr hR)),
          PathClasses.loop ((q.trans ((diskCircle hr hR).map F.continuous)).trans q.symm) = g ^ l) :
    Seen j o s := by
  intro g hg
  obtain ⟨l, hl, R, r, hr, hR, F, U, ext, q, he⟩ := h g hg
  let center : Disk R := ⟨0, by rw [norm_zero]; exact hr.trans hR⟩
  refine ⟨U center, fun O ho hy => ?_⟩
  obtain ⟨ε, hε, sm⟩ := Metric.isOpen_iff.mp (ho.preimage U.continuous) center hy
  let a : Ioo (0 : ℝ) R := ⟨r, hr, hR⟩
  let b : Ioo (0 : ℝ) R := ⟨min r (ε / 2), lt_min hr (half_pos hε),
    (min_le_left _ _).trans_lt hR⟩
  have hb : b.val < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  let x : Ioo (0 : ℝ) R → X := fun t => F (diskPoint t.property.1 t.property.2)
  let γ : ∀ t, Path (x t) (x t) := fun t =>
    (diskCircle t.property.1 t.property.2).map F.continuous
  have hx : Continuous x := by
    unfold x diskPoint
    fun_prop
  have hc : Continuous (fun t : (Ioo (0 : ℝ) R) × I => γ t.1 t.2) := by
    apply F.continuous.comp (f := fun t : (Ioo (0 : ℝ) R) × I =>
      diskCircle t.1.property.1 t.1.property.2 t.2)
    simp only [diskCircle, Path.coe_mk_mk]
    unfold circleMap
    fun_prop
  obtain ⟨p, hp⟩ := slide (convex_Ioo _ _) a b x hx γ hc q
  refine ⟨l, hl.ne', x b, p, γ b, ?_, hp.trans he⟩
  intro t
  change j (F (diskCircle b.property.1 b.property.2 t)) ∈ O
  rw [ext]
  apply sm
  change dist (circleMap 0 b.val ((t : ℝ) * (2 * Real.pi))) 0 < ε
  rw [dist_zero_right, norm_circleMap_zero, abs_of_pos b.property.1]
  exact hb

/-- The standard positive circle, with angle `2πt` and base point `1`. -/
def positiveCircle : Path (⟨1, one_ne_zero⟩ : {z : ℂ // z ≠ 0}) ⟨1, one_ne_zero⟩ where
  toFun t := ⟨circleMap 0 1 ((t : ℝ) * (2 * Real.pi)), circleMap_ne_center one_ne_zero⟩
  continuous_toFun := by unfold circleMap; fun_prop
  source' := by apply Subtype.ext; simp [circleMap]
  target' := by apply Subtype.ext; simp [circleMap, Complex.exp_two_pi_mul_I]

/-- Punctured-plane charts with an extension through zero may be restricted
to the disk of radius two and tested on the positive unit circle. -/
theorem seen_of_charts (j : C(X, Y)) (o : X) (s : Set (FundamentalGroup X o))
    (h : ∀ g ∈ s, ∃ l : ℕ, 0 < l ∧
      ∃ (F : C({z : ℂ // z ≠ 0}, X)) (U : C(ℂ, Y)),
        (∀ z, j (F z) = U z.val) ∧
        ∃ q : Path o (F ⟨1, one_ne_zero⟩),
          PathClasses.loop ((q.trans (positiveCircle.map F.continuous)).trans q.symm) = g ^ l) :
    Seen j o s := by
  apply seen_of_disks
  intro g hg
  obtain ⟨l, hl, F, U, ext, q, he⟩ := h g hg
  let f : C(PuncturedDisk 2, X) := ⟨fun z => F ⟨z.val, z.property.1⟩, by fun_prop⟩
  let u : C(Disk 2, Y) := ⟨fun z => U z.val, by fun_prop⟩
  have e : f (diskPoint zero_lt_one one_lt_two) = F ⟨1, one_ne_zero⟩ :=
    congrArg F (Subtype.ext Complex.ofReal_one)
  refine ⟨l, hl, 2, 1, zero_lt_one, one_lt_two, f, u, fun z => ext ⟨z.val, z.property.1⟩,
    q.cast rfl e, ?_⟩
  exact he

end LeanK6.PeriodMaps.Sphere.LocalSystems.Edge
