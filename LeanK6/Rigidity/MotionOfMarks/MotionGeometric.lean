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

public import LeanK6.Rigidity.MotionOfMarks.MotionIsotopy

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

variable {α : Type*} (w : List α) {r : ℝ} (a : T.Thin r)
 (e : Fin w.length ≃ J) (f : Frames w.length)
 (s : Path (basepoint w) (projectFramed w (a.orbit e 1,f)))

variable (gl : SphericalChart.StableWitness.Gluing T)

def Thin.twistAt (C : T.Seam) : Γ w := atLoop w s (a.seamPath gl C e f)

def Thin.rotateAt (i : J) : Γ w :=
  frameOnlyLoop w (a.orbit e 1) f (framePath e f (Pi.single i 1)) s

omit [Fintype J] in
theorem rotateAt_frame (i : J) (t : I) (j : Fin w.length) :
    (framePath e f (Pi.single i 1) t j).val =
      if e j = i then (f j).val * (positiveCircle t : ℂ) else (f j).val := by
  rw [framePath_val]
  by_cases h : e j = i <;> simp [h]

theorem Thin.edge_is_twist : a.edgeTurn w e f s gl = a.twistAt w e f s gl := by
  funext C
  rw [Thin.edgeTurn_eq,Thin.twistAt]
  apply congrArg (atLoop w s)
  apply Path.ext
  funext t
  apply Prod.ext
  · apply Subtype.ext
    funext i
    change ((spoke (seamDial gl C)).map (a.orbit e).continuous t).val i =
      (a.seamPath gl C e f t).1.val i
    rw [axis_rotation]
    exact (a.seamPath_formula gl C e f t i).1.symm
  funext i
  apply Subtype.ext
  change (framePath e f (localFrame C.val) t i).val = ((a.seamPath gl C e f t).2 i).val
  obtain ⟨_,d,n⟩ := a.seamPath_tangent gl C e f t i
  rw [n,d.deriv,framePath_val]

theorem Thin.mark_is_rotation : a.markTurn w e f s = a.rotateAt w e f s :=
  funext (a.markTurn_eq w e f s)

def Thin.generators : Set (Γ w) :=
  Set.range (a.twistAt w e f s gl) ∪ Set.range (a.rotateAt w e f s)

theorem Thin.generators_finite :
    (a.generators w e f s gl).Finite := (Set.finite_range _).union (Set.finite_range _)

theorem Thin.generators_commute :
    ∀ x ∈ a.generators w e f s gl, ∀ y ∈ a.generators w e f s gl, Commute x y := by
  rw [Thin.generators,←a.edge_is_twist,←a.mark_is_rotation]
  rintro _ (⟨C,rfl⟩|⟨i,rfl⟩) _ (⟨D,rfl⟩|⟨j,rfl⟩) <;>
    exact evaluated_commute _ _ _

theorem Thin.twistAt_forget (C : T.Seam) :
    FramedLifts.forget w (a.twistAt w e f s gl C) =
      FramedLifts.forget w (rigidLoop w (Thin.selection e (seamDial gl C)) (seamCenter gl C r)
        (a.disk e (seamDial gl C) (seamDial_hit gl C)) f s) := by
  rw [Thin.twistAt,rigidLoop,forget_atLoop,forget_atLoop]
  rfl

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (θ : α → Kˣ) (ρ : DiskBraids.colored w →* Module.End K V)
  (N : ℕ) (n : 0 < N) (ph : ∀ i, θ i ^ N = 1) (kill : ∀ b ∈ turns w, (ρ b)^N = 1)

include ph kill in
theorem Thin.twistAt_pow (C : T.Seam) :
    (framedAction w θ ρ (a.twistAt w e f s gl C))^N = 1 := by
  rw [framedAction_pow_forget w θ ρ N ph,a.twistAt_forget,
    ←framedAction_pow_forget w θ ρ N ph]
  exact rigidLoop_pow w θ ρ N ph kill _ _ (a.radius_pos _) _ _ _

include n ph kill in
theorem Thin.generators_torsion : ∀ x ∈ a.generators w e f s gl,
    IsOfFinOrder (framedAuto w θ ρ x) := by
  rintro _ (⟨C,rfl⟩|⟨i,rfl⟩)
  · exact isOfFinOrder_iff_pow_eq_one.mpr
      ⟨N,n,framedAuto_pow w θ ρ N _ (a.twistAt_pow w e f s gl θ ρ N ph kill C)⟩
  exact isOfFinOrder_iff_pow_eq_one.mpr
    ⟨N,n,framedAuto_pow w θ ρ N _ (frameOnlyLoop_pow w θ ρ N ph _ _ _ _)⟩

end Cluster.ExpansionData

end LeanK6.PeriodMaps.Sphere.Geo
end
