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

public import LeanK6.Rigidity.DiskTransport.Smooth
public import LeanK6.Rigidity.DiskTransport.Shrinking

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

def length (ρ : ℝ) (s : I) : ℂ := (ρ:ℂ) * (s:ℝ)

theorem length_continuous (ρ : ℝ) : Continuous (length ρ) := by unfold length; fun_prop

theorem length_bound {ρ : ℝ} (h : 0 < ρ) (s : I) : ‖length ρ s‖ ≤ ρ := by
  rw [length,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos h,abs_of_nonneg s.property.1]
  exact mul_le_of_le_one_right h.le s.property.2

theorem length_ne {ρ : ℝ} (h : 0 < ρ) {s : I} (hs : s ≠ 0) : length ρ s ≠ 0 := by
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr h.ne')
    (Complex.ofReal_ne_zero.mpr fun e => hs (Subtype.ext e))

variable {C : Tree m} {x : Stable m r} {c : Moduli.Chart C x}
  {Y : Type*} [TopologicalSpace Y] {p : C(Y,C.Shape)} {g : C.Node → Germ Y} {ρ : ℝ}
  {a : C.Flags r}

structure Loop (p : C(Y,C.Shape)) (g : C.Node → Germ Y) (a : C.Flags r) where
  path : C(I × I,Y)
  scale : C(I,I)
  start : scale 0 = 0
  positive : ∀ s : I, s ≠ 0 → scale s ≠ 0
  constant : ∀ q, p (path q) = (Moduli.Chart.origin C).1
  matchEnds : ∀ s V z, (a.2 V).val.val * (g V).value (path (s,0),z) = (g V).value (path (s,1),z)

def Square.Punctured {x : Stable m r} {b : Gauge m r} (H : Square x b) : Prop :=
  ∀ s : I, s ≠ 0 → ∀ t, H.point (s,t) ∈ Set.range Roots.toStable

namespace Loop
variable (hm : 2 ≤ m) (w : Small c p g ρ) (u : Loop p g a)

def near (q : I × I) : c.domain :=
  ⟨coordinates p g (u.path q,length ρ (u.scale q.1)),w.mem _ _ (length_bound w.pos (u.scale q.1))⟩

theorem near_cont : Continuous (u.near w) := by
  apply Continuous.subtype_mk
  let z : I × I → Y × ℂ := fun q => (u.path q,length ρ (u.scale q.1))
  have e : Continuous z :=
    u.path.continuous.prodMk ((length_continuous ρ).comp (u.scale.continuous.comp continuous_fst))
  exact continuous_iff_continuousAt.mpr fun q =>
    (w.continuous (u.path q) (length_bound w.pos (u.scale q.1))).comp (f:=z) (e.continuousAt (x:=q))

def square : Square x (C.includeFlags r hm a) where
  point := ⟨fun q => (enter c hm (u.near w q)).val, continuous_subtypeVal.comp
    ((c.param hm).symm.continuous.comp (u.near_cont w))⟩
  zero t := by
    apply enter_center
    change coordinates p g (u.path (0,t),length ρ (u.scale 0)) = _
    rw [u.start,show length ρ 0 = 0 by simp [length],coordinates_zero,u.constant]
    rfl
  ends s := by
    apply enter_change
    exact Prod.ext ((u.constant (s,0)).trans (u.constant (s,1)).symm) (funext fun V =>
      u.matchEnds s V (length ρ (u.scale s)))

theorem punctured : (u.square hm w).Punctured :=
  fun s hs t => enter_smooth c hm (p:=u.near w (s,t))
    (w.nonzero (u.path (s,t)) (length_bound w.pos (u.scale s)) (length_ne w.pos (u.positive s hs)))

theorem normal (s t : I) (V : C.Node) :
    C.normals (forget ((u.square hm w).point (s,t))) V =
      (g V).value (u.path (s,t),length ρ (u.scale s)) ^ r :=
  enter_power c hm (u.near w (s,t)) V

end Loop

end LeanK6.Divisibility.RootForms.Collar
end
