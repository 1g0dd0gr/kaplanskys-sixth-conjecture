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

public import LeanK6.Rigidity.DiskTransport.Section
public import LeanK6.Rigidity.DiskTransport.Winding

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Collar

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Moduli Orbifold
open scoped unitInterval Classical

variable {m r : ℕ} [NeZero r]

def radius : C(I,I) :=
  ⟨fun s => ⟨min 1 (2*(s:ℝ)),le_min zero_le_one (mul_nonneg (by norm_num) s.property.1),
      min_le_left _ _⟩, by fun_prop⟩

def parameter : C(I,I) :=
  ⟨fun s => ⟨max 0 (2*(s:ℝ)-1),le_max_left _ _,max_le zero_le_one
      (by linarith [s.property.2])⟩, by fun_prop⟩

theorem radius_zero : radius 0 = 0 := by
  apply Subtype.ext
  change min (1:ℝ) (2*0) = 0
  norm_num

theorem radius_positive (s : I) (h : s ≠ 0) : radius s ≠ 0 := by
  have p : 0 < (s:ℝ) := lt_of_le_of_ne s.property.1 fun e => h (Subtype.ext e.symm)
  intro e
  exact (lt_min (show (0:ℝ)<1 by norm_num) (mul_pos (by norm_num) p)).ne'
    (congrArg Subtype.val e)

theorem first {s : I} (h : (s:ℝ) ≤ 1/2) : parameter s = 0 ∧ (radius s:ℝ) = 2*(s:ℝ) := by
  exact ⟨Subtype.ext (max_eq_left (by linarith : 2*(s:ℝ)-1 ≤ 0)),
    min_eq_right (by linarith)⟩

theorem second {s : I} (h : 1/2 ≤ (s:ℝ)) : radius s = 1 ∧ (parameter s:ℝ) = 2*(s:ℝ)-1 := by
  exact ⟨Subtype.ext (min_eq_left (by linarith : 1 ≤ 2*(s:ℝ))),
    max_eq_right (by linarith)⟩

theorem parameter_one : parameter 1 = 1 := by
  apply Subtype.ext
  change max (0:ℝ) (2*1-1) = 1
  norm_num

variable {C : Tree m}

def angular (r : ℕ) (j : C.Node → ℤ) (V : C.Node) : Germ I :=
  Germ.linear ⟨lift r (j V),lift_continuous r (j V)⟩ (lift_ne r (j V))

omit [NeZero r] in
theorem angular_end {a : C.Flags r} {j : C.Node → ℤ} (h : Indices a j) (V : C.Node) (z : ℂ) :
    (a.2 V).val.val * (angular r j V).value (0,z) = (angular r j V).value (1,z) := by
  change (a.2 V).val.val * (lift r (j V) 0 * z) = lift r (j V) 1 * z
  rw [h.ends,lift_start,one_mul]

structure Framed (a : C.Flags r) where
  index : C.Node → ℤ
  angles : Indices a index
  germ : C.Node → Germ I
  derivative : ∀ V, (angular r index V).derivative = (germ V).derivative
  endpoint : ∀ V z, (a.2 V).val.val * (germ V).value (0,z) = (germ V).value (1,z)

namespace Framed
variable {a : C.Flags r}

def standard {j : C.Node → ℤ} (h : Indices a j) : Framed a where
  index := j
  angles := h
  germ := angular r j
  derivative _ := rfl
  endpoint := angular_end h

variable (F : Framed a)

def shape (C : Tree m) : C(I,C.Shape) := ContinuousMap.const I (Moduli.Chart.origin C).1

def family : C.Node → Germ (I × I) :=
  interpolate (angular r F.index) F.germ F.derivative

def loop : Loop (constantShape (shape C)) F.family a where
  path := ⟨fun q => (parameter q.1,q.2),(parameter.continuous.comp continuous_fst).prodMk
    continuous_snd⟩
  scale := radius
  start := radius_zero
  positive := radius_positive
  constant _ := rfl
  matchEnds s V z := by
    let w := (a.2 V).val.val
    let b : ℂ := (parameter s:ℝ)
    let D := angular r F.index V
    change w * ((1-b) * D.value (0,z) + b * (F.germ V).value (0,z)) =
      (1-b) * D.value (1,z) + b * (F.germ V).value (1,z)
    rw [← angular_end F.angles V z,← F.endpoint]
    unfold w
    ring

variable {x : Stable m r} (c : Moduli.Chart C x)

def Fits (ρ : ℝ) : Prop := Small c (constantShape (shape C)) F.family ρ

theorem fits : ∃ ρ, F.Fits c ρ := shrink_between c (shape C) (angular r F.index)
  F.germ F.derivative (fun _ => c.center_in)

end Framed

end LeanK6.Divisibility.RootForms.Collar
end
