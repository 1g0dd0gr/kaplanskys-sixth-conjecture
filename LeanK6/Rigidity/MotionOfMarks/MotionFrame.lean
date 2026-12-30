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

public import LeanK6.Rigidity.MotionOfMarks.MotionWinding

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

variable {J : Type} [Fintype J] {z v : J → ℂ → ℂ}
  {T : ExpansionData z} {A : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card}
  {L : Mark.FrameLaurent v} (M : T.StableLimit A L)
  {r R : ℝ} {m : ℕ} (e : Fin m ≃ J)

def depthVector (T : ExpansionData z) (A : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card) :
    J → ℤ := fun i => T.terminalDepth A i

private theorem recover_frame (x y t u : ℂ) (n : ℕ)
    (ny : y ≠ 0) (nt : t ≠ 0) (nu : u ≠ 0) :
    y * (x / (t*u)^n / (y / t^n) * u ^ (n : ℤ)) = x := by
  rw [zpow_natCast,mul_pow]
  field_simp

theorem StableLimit.total_winding (hr : 0 < r) (le : r < R) (lt : r < M.radius)
    (frames : C(Parameter R, Frames m))
    (read : ∀ t i, (frames t i).val = v (e i) t.val)
    (p : Path (corePoint r R hr le) (corePoint r R hr le))
    (pos : ∀ u, (p u).val = (r:ℂ) * (positiveCircle u : ℂ)) :
    loop (p.map frames.continuous) =
      windFrames e (frames (corePoint r R hr le))
        (Multiplicative.ofAdd (M.componentFrames.exp + T.depthVector A)) := by
  obtain ⟨q,eq,wind⟩ := M.component_winding r hr lt
  let f := frames (corePoint r R hr le)
  have uq : windUnits (Multiplicative.ofAdd M.componentFrames.exp) = loop q := wind.symm
  rw [windFrames,MonoidHom.comp_apply,ofAdd_add,map_mul,uq,windUnits_loop,←SNC.loop_pointMul,
    reframe,SNC.pushAt_loop]
  apply congrArg loop
  apply Path.ext
  funext u i
  apply Subtype.ext
  change (frames (p u) i).val =
    (f i).val * ((q u (e i) * framePower (T.depthVector A) u (e i) : ℂˣ) : ℂ)
  have y : (f i).val = v (e i) r := read _ _
  have ny : v (e i) r ≠ 0 := y ▸ (f i).property
  have a : (Mark.positive (Mark.radiusUnit r hr) u : ℂ) =
      (r:ℂ) * (positiveCircle u : ℂ) := rfl
  rw [read,pos,y,Units.val_mul,eq,a,framePower_val,terminalFrame,terminalFrame]
  exact (recover_frame _ _ _ _ _ ny (Complex.ofReal_ne_zero.mpr hr.ne')
    (Circle.coe_ne_zero _)).symm

end Cluster.ExpansionData

end LeanK6.PeriodMaps.Sphere.Geo
end
