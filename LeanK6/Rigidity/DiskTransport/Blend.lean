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

public import LeanK6.Rigidity.DiskTransport.Germs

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

namespace Germ
variable {Y : Type*} [TopologicalSpace Y]

def linear (d : C(Y,ℂ)) (h : ∀ y, d y ≠ 0) : Germ Y where
  value p := d p.1 * p.2
  slope p := d p.1
  zero _ := mul_zero _
  frame _ := h _
  limit _ := (d.continuous.comp continuous_fst).continuousAt
  chart _ := Eventually.of_forall fun p =>
    ⟨((d.continuous.comp continuous_fst).mul continuous_snd).continuousAt, by
      simpa only [mul_one] using (hasDerivAt_id' p.2).const_mul (d p.1)⟩

def mix (u v : Y × ℂ → ℂ) (p : (I × Y) × ℂ) : ℂ :=
  (1-(p.1.1:ℝ):ℂ) * u (p.1.2,p.2) + (p.1.1:ℝ) * v (p.1.2,p.2)

theorem mix_cont {u v : Y × ℂ → ℂ} {p : (I × Y) × ℂ}
    (hu : ContinuousAt u (p.1.2,p.2)) (hv : ContinuousAt v (p.1.2,p.2)) :
    ContinuousAt (mix u v) p := by
  have H : Continuous (fun q : (I × Y) × ℂ => (q.1.2,q.2)) := continuous_fst.snd.prodMk continuous_snd
  have K : Continuous (fun q : (I × Y) × ℂ => ((q.1.1:ℝ):ℂ)) := by fun_prop
  exact ((continuousAt_const.sub K.continuousAt).mul (hu.comp (f:=fun q : (I × Y) × ℂ => (q.1.2,q.2)) H.continuousAt)).add
    (K.continuousAt.mul (hv.comp (f:=fun q : (I × Y) × ℂ => (q.1.2,q.2)) H.continuousAt))

variable (f g : Germ Y) (e : f.derivative = g.derivative)

def blend (e : f.derivative = g.derivative) : Germ (I × Y) where
  value := mix f.value g.value
  slope := mix f.slope g.slope
  zero y := by simp [mix,f.zero,g.zero]
  frame y := by
    have d : g.slope (y.2,0) = f.slope (y.2,0) := congrFun e.symm _
    rw [mix,d,← add_mul,sub_add_cancel,one_mul]
    exact f.frame y.2
  limit y := mix_cont (f.limit y.2) (g.limit y.2)
  chart y := by
    have c : Continuous (fun p : (I × Y) × ℂ => (p.1.2,p.2)) := continuous_fst.snd.prodMk continuous_snd
    filter_upwards [(c.tendsto (y,0)).eventually (f.chart y.2),
      (c.tendsto (y,0)).eventually (g.chart y.2)] with p hf hg
    exact ⟨mix_cont hf.1 hg.1,(hf.2.const_mul (1-(p.1.1:ℝ):ℂ)).add
      (hg.2.const_mul ((p.1.1:ℝ):ℂ))⟩

theorem blend_derivative (s : I) (y : Y) :
    (f.blend g e).derivative (s,y) = f.derivative y := by
  change (1-(s:ℝ):ℂ) * f.derivative y + (s:ℝ) * g.derivative y = _
  rw [← e,← add_mul,sub_add_cancel,one_mul]

theorem blend_zero (y : Y) (z : ℂ) :
    (f.blend g e).value ((0,y),z) = f.value (y,z) := by simp [blend,mix]

theorem blend_one (y : Y) (z : ℂ) :
    (f.blend g e).value ((1,y),z) = g.value (y,z) := by simp [blend,mix]

theorem blend_radius [CompactSpace Y] :
    ∃ ρ, 0 < ρ ∧ (f.blend g e).Regular ρ := (f.blend g e).shrink

end Germ

end LeanK6.Divisibility.RootForms.Collar
end
