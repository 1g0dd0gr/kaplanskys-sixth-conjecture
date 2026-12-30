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

public import LeanK6.Rigidity.MotionOfMarks.MotionTurns
public import LeanK6.Rigidity.MotionOfMarks.MotionSupports

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6900
set_option synthInstance.maxHeartbeats 180000

namespace LeanK6.PeriodMaps.Sphere.Geo
open Filter Set Metric Topology
open scoped Classical OnePoint BigOperators Topology unitInterval
open LeanK6.PeriodMaps.Atlas PathClasses
open LeanK6.ColoredSpheres.Braid DiskBraids
open ColoredDisk ColoredDisk.FramedLifts
open Rotate Cluster

namespace Cluster.ExpansionData
variable {J : Type} [Fintype J] {z : J → ℂ → ℂ} {T : ExpansionData z}

variable (gl : SphericalChart.StableWitness.Gluing T)
  (C : T.Seam) {r : ℝ} (a : T.Thin r) {m : ℕ} (e : Fin m ≃ J) (f : Frames m)

def turnMap (r : ℝ) (t : I) : ℂ ≃ₜ ℂ :=
  Annular.homeo (seamCenter gl C r) (seamRadius C r) t.val

def turnSphere (r : ℝ) (t : I) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  (turnMap gl C r t).onePointCongr

def moved (r : ℝ) := {x : OnePoint ℂ | turnSphere gl C r 1 x ≠ x}

theorem turn_continuous : Continuous (fun u : I × ℂ => turnMap gl C r u.1 u.2) :=
  (Annular.continuous_turn _ _).comp
    ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)

theorem turn_start (x : OnePoint ℂ) : turnSphere gl C r 0 x = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe x => exact congrArg ((↑) : ℂ → OnePoint ℂ) (Annular.turn_zero _ _ x)

include a in
theorem moved_inside (x : ℂ) (h : (x : OnePoint ℂ) ∈ moved gl C r) :
    x ∈ seamBand gl C r := by
  by_contra n
  exact h (congrArg ((↑) : ℂ → OnePoint ℂ) (Annular.supported (a.radius_pos _) n))

include a in
theorem disjoint_twists : Pairwise (fun C D : T.Seam =>
    Disjoint (moved gl C r) (moved gl D r)) := by
  intro C D n
  rw [Set.disjoint_left]
  intro x
  induction x using OnePoint.rec with
  | infty => exact fun h => False.elim (h rfl)
  | coe x =>
    exact fun h j => Set.disjoint_left.mp (bands_disjoint gl a n)
      (moved_inside gl C a x h) (moved_inside gl D a x j)

def Thin.seamPath : Path ((a.orbit e 1,f) : Ordered m) (a.orbit e 1,f) :=
  Rotate.Node.twistedBoundary (Thin.selection e (seamDial gl C)) (seamCenter gl C r)
    (a.disk e (seamDial gl C) (seamDial_hit gl C)) f (localFrame C.val ∘ e)

theorem Thin.seamPath_formula (t : I) (i : Fin m) :
    (a.seamPath gl C e f t).1.val i =
      coordinate (Thin.selection e (seamDial gl C)) (seamCenter gl C r)
        (positiveCircle t) (a.orbit e 1) i ∧
      ((a.seamPath gl C e f t).2 i).val =
        (f i).val * (positiveCircle t : ℂ) ^ localFrame C.val (e i) :=
  ⟨rfl,rfl⟩

theorem Thin.seamPath_tangent (t : I) (i : Fin m) :
    let x := (a.orbit e 1).val i
    (a.seamPath gl C e f t).1.val i = turnMap gl C r t x ∧
      HasDerivAt (turnMap gl C r t) ((positiveCircle t : ℂ) ^ localFrame C.val (e i)) x ∧
      ((a.seamPath gl C e f t).2 i).val =
        (f i).val * deriv (turnMap gl C r t) x := by
  let x := (a.orbit e 1).val i
  have d : 0 < seamRadius C r := a.radius_pos _
  have g :
      (a.seamPath gl C e f t).1.val i = turnMap gl C r t x ∧
        HasDerivAt (turnMap gl C r t) ((positiveCircle t : ℂ) ^ localFrame C.val (e i)) x := by
    simp only [(a.seamPath_formula gl C e f t i).1,coordinate,localFrame,seam_selection gl C e]
    by_cases h : e i ∈ C.val
    · rw [ite_eq_left h,ite_eq_left h,zpow_one]
      have b := seam_inside gl C a h
      exact ⟨(Annular.homeo_inside d b.le t).symm, Annular.derivative_inside d b t⟩
    rw [ite_eq_right h,ite_eq_right h,zpow_zero]
    have b := seam_outside gl C a h
    exact ⟨(Annular.homeo_outside d b.le t.val).symm,Annular.derivative_outside d b t⟩
  refine ⟨g.1,g.2,?_⟩
  rw [g.2.deriv]
  exact (a.seamPath_formula gl C e f t i).2

theorem component_constant (u : Rotate.Node.Param) (i : Fin m) :
    Rotate.Node.componentFrame (Thin.selection e (seamDial gl C)) f (localFrame C.val ∘ e) u.val i =
      (f i).val := by
  rw [Rotate.Node.componentFrame_eq _ _ _ (Rotate.Node.param_ne u)]
  simp only [Rotate.Node.degree,
    seam_selection gl C e,Function.comp_apply,localFrame]
  by_cases h : e i ∈ C.val <;> simp [h]

end Cluster.ExpansionData

end LeanK6.PeriodMaps.Sphere.Geo
end
