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

public import LeanK6.Rigidity.Cohomology.Sphere.StableFrames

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

section
variable {H G : Type*} [Group G]

def integerPhase (g : G) : Multiplicative (H → ℤ) →* (H → G) where
  toFun v i := g ^ v.toAdd i
  map_one' := by
    funext i
    change g ^ (0 : ℤ) = 1
    rw [zpow_zero]
  map_mul' u v := funext fun i => zpow_add g (u.toAdd i) (v.toAdd i)
end

section
variable {H : Type}

def windDial : Multiplicative (H → ℤ) →* FundamentalGroup (H → Circle) 1 :=
  (PathClasses.pi (Y:=fun _ : H => Circle) 1).toMonoidHom.comp (integerPhase (loop positiveCircle))

theorem windDial_axis [DecidableEq H] (i : H) :
    windDial (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) = loop (spoke i) := by
  let p : H → Path (1 : Circle) 1 := fun j => if j = i then positiveCircle else Path.refl 1
  have h : integerPhase (loop positiveCircle) (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) =
      fun j => loop (p j) := by
    funext j
    change loop positiveCircle ^ ((Pi.single i (1 : ℤ) : H → ℤ) j) = _
    by_cases n : j = i
    · simp [n,p]
    simp [n,p,PathClasses.refl]
  exact (congrArg (PathClasses.pi (Y:=fun _ : H => Circle) 1) h).trans
    (PathClasses.pi_loop (Y:=fun _ : H => Circle) (y:=1) p)

theorem windDial_one : windDial (Multiplicative.ofAdd (1 : H → ℤ)) = loop driving := by
  have h : integerPhase (loop positiveCircle) (Multiplicative.ofAdd (1 : H → ℤ)) =
      fun _ => loop positiveCircle :=
    funext fun _ => zpow_one (loop positiveCircle)
  exact (congrArg (PathClasses.pi (Y:=fun _ : H => Circle) 1) h).trans
    (PathClasses.pi_loop (Y:=fun _ : H => Circle) (y:=1) (fun _ => positiveCircle))
end

section
variable {J : Type} {m : ℕ} (e : Fin m ≃ J) (f : Frames m)

def scaleFrames : C(J → ℂˣ, Frames m) where
  toFun u i := ⟨(f i).val * (u (e i) : ℂ),mul_ne_zero (f i).property (u (e i)).ne_zero⟩
  continuous_toFun := continuous_pi (fun i =>
    (continuous_const.mul (Units.continuous_val.comp (continuous_apply (e i)))).subtype_mk _)

theorem scaleFrames_base : scaleFrames e f 1 = f := by
  funext i
  exact Subtype.ext (mul_one (f i).val)

def reframe : FundamentalGroup (J → ℂˣ) 1 →* FundamentalGroup (Frames m) f :=
  SNC.pushAt (scaleFrames e f) (scaleFrames_base e f)

def windUnits : Multiplicative (J → ℤ) →* FundamentalGroup (J → ℂˣ) 1 :=
  (PathClasses.pi (Y:=fun _ : J => ℂˣ) 1).toMonoidHom.comp (integerPhase (loop (Mark.positive 1)))

def windFrames : Multiplicative (J → ℤ) →* FundamentalGroup (Frames m) f :=
  (reframe e f).comp windUnits

def framePower (b : J → ℤ) : Path (1 : J → ℂˣ) 1 :=
  Path.pi (χ:=fun _ : J => ℂˣ) (as:=1) (bs:=1) (fun i => Mark.pointZPow (Mark.positive 1) (b i))

theorem framePower_val (b : J → ℤ) (t : I) (i : J) :
    (framePower b t i : ℂ) = (positiveCircle t : ℂ) ^ (b i) := by
  change (((Mark.positive 1 t) ^ b i : ℂˣ) : ℂ) = _
  rw [Units.val_zpow_eq_zpow_val,Mark.positive_apply,one_mul,Circle.toUnits_apply]
  rfl

theorem windUnits_loop (b : J → ℤ) :
    windUnits (Multiplicative.ofAdd b) = loop (framePower b) := by
  rw [framePower,← PathClasses.pi_loop]
  change PathClasses.pi (Y:=fun _ : J => ℂˣ) 1 (fun i => loop (Mark.positive 1) ^ b i) = _
  exact congrArg _ (funext fun i => (Mark.loop_pointZPow _ _).symm)

def framePath (b : J → ℤ) : Path f f :=
  ((framePower b).map (scaleFrames e f).continuous).cast
    (scaleFrames_base e f).symm (scaleFrames_base e f).symm

theorem framePath_val (b : J → ℤ) (t : I) (i : Fin m) :
    (framePath e f b t i).val = (f i).val * (positiveCircle t : ℂ) ^ (b (e i)) := by
  change (f i).val * (framePower b t (e i) : ℂ) = _
  rw [framePower_val]

theorem windFrames_loop (b : J → ℤ) :
    windFrames e f (Multiplicative.ofAdd b) = loop (framePath e f b) := by
  rw [windFrames,MonoidHom.comp_apply,windUnits_loop,reframe,SNC.pushAt_loop]
  rfl

end

end Cluster.ExpansionData

end LeanK6.PeriodMaps.Sphere.Geo
end
