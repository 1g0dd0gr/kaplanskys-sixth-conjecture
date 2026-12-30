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

public import LeanK6.Rigidity.Cohomology.Sphere.FramedSphereKernel
public import LeanK6.Rigidity.Cohomology.Sphere.PetalUnit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Geo.Latitude Geo.Petal
open scoped Classical

variable {n : ℕ}

abbrev PolePlane (f : F n) := {c : ℂ // ∀ i, c ≠ f.1.val i}
abbrev Gauge (f : F n) := PolePlane f × ℂ × Needle

def gaugeParams (f : F n) (w : Gauge f) : Params n :=
  (⟨(f,w.1.val),w.1.property⟩,w.2)

def gaugeHomeo (f : F n) : Gauge f ≃ₜ {x : Ordered (n+3) // normalize n x = f} where
  toFun w := ⟨affine (gaugeParams f w),norm_affine _⟩
  invFun x := let w := normParams x.val
    (⟨w.1.val.2,fun i => by
        have p := w.1.property i
        change w.1.val.2 ≠ (normalize n x.val).1.val i at p
        rw [x.property] at p
        exact p⟩,w.2)
  left_inv w := by simp only [normParams_affine]; rfl
  right_inv x := by
    apply Subtype.ext
    change affine _ = x.val
    rw [←affine_normParams x.val]
    congr 1
    apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext x.property.symm rfl
    · rfl
  continuous_toFun :=
    (affine_cont.comp (((continuous_const.prodMk (continuous_subtypeVal.comp continuous_fst)).subtype_mk _).prodMk
      continuous_snd)).subtype_mk _
  continuous_invFun := by
    have h := normParams_cont.comp (continuous_subtypeVal :
      Continuous (Subtype.val : {x : Ordered (n+3) // normalize n x = f} → Ordered (n+3)))
    exact (continuous_snd.comp (continuous_subtypeVal.comp (continuous_fst.comp h))).subtype_mk _ |>.prodMk
      (continuous_snd.comp h)

def rigidGauge (f : F n) (w : Gauge f) (t : unitInterval) : Gauge f :=
  (w.1,w.2.1,⟨w.2.2.val * Pulse.unit t, mul_ne_zero w.2.2.property (Complex.exp_ne_zero _)⟩)

theorem rigidGauge_cont (f : F n) (w : Gauge f) : Continuous (rigidGauge f w) :=
  continuous_const.prodMk (continuous_const.prodMk ((continuous_const.mul Pulse.unit_cont).subtype_mk _))

def rigidGaugeLoop (f : F n) (w : Gauge f) : Path w w where
  toFun := rigidGauge f w
  continuous_toFun := rigidGauge_cont f w
  source' := by
    refine Prod.ext rfl ?_
    refine Prod.ext rfl ?_
    apply Subtype.ext
    simp [rigidGauge]
  target' := by
    refine Prod.ext rfl ?_
    refine Prod.ext rfl ?_
    apply Subtype.ext
    simp [rigidGauge]

theorem rigidGauge_point (f : F n) (w : Gauge f) (t : unitInterval) (i : Fin (n+3)) :
    raw (gaugeParams f (rigidGauge f w t)) i =
      w.2.1 + Pulse.unit t * (raw (gaugeParams f w) i - w.2.1) := by
  induction i using Fin.cases with
  | zero => simp [raw,gaugeParams,rigidGauge]
  | succ i =>
    simp only [raw,Fin.cases_succ,gaugeParams,rigidGauge,den,add_sub_cancel_left]
    ring

theorem rigidGauge_frame (f : F n) (w : Gauge f) (t : unitInterval) (i : Fin (n+3)) :
    (rawFrame (gaugeParams f (rigidGauge f w t)) i).val =
      Pulse.unit t * (rawFrame (gaugeParams f w) i).val := by
  induction i using Fin.cases with
  | zero => simp [rawFrame,gaugeParams,rigidGauge]; ring
  | succ i => simp only [rawFrame,Fin.cases_succ,gaugeParams,rigidGauge,den]; ring

def rimPole (f : F n) (i : Fin (n+2)) (r : ℝ) (t : unitInterval) : ℂ :=
  f.1.val i + (r:ℂ)*Pulse.unit t

theorem rimPole_cont (f : F n) (i : Fin (n+2)) (r : ℝ) : Continuous (rimPole f i r) :=
  continuous_const.add (continuous_const.mul Pulse.unit_cont)

theorem rimPole_avoid (f : F n) (i : Fin (n+2)) {r : ℝ} (hr : 0<r)
    (small : ∀ j, j≠i → r < ‖f.1.val j-f.1.val i‖) (t : unitInterval) (j : Fin (n+2)) :
    rimPole f i r t ≠ f.1.val j := by
  intro e
  have eq : f.1.val j-f.1.val i = (r:ℂ)*Pulse.unit t := by
    unfold rimPole at e
    rw [←e,add_sub_cancel_left]
  have he : ‖f.1.val j-f.1.val i‖ = r := by
    rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,Pulse.unit_norm,mul_one]
  by_cases h : j=i
  · subst j
    simp only [sub_self,norm_zero] at he
    linarith
  · exact (small j h).ne he.symm

def polePoint (f : F n) (i : Fin (n+2)) {r : ℝ} (hr : 0<r)
    (small : ∀ j, j≠i → r < ‖f.1.val j-f.1.val i‖) : PolePlane f :=
  ⟨f.1.val i+(r:ℂ),by simpa [rimPole] using rimPole_avoid f i hr small 0⟩

def poleRim (f : F n) (i : Fin (n+2)) {r : ℝ} (hr : 0<r)
    (small : ∀ j, j≠i → r < ‖f.1.val j-f.1.val i‖) :
    Path (polePoint f i hr small) (polePoint f i hr small) where
  toFun t := ⟨rimPole f i r t,rimPole_avoid f i hr small t⟩
  continuous_toFun := (rimPole_cont f i r).subtype_mk _
  source' := Subtype.ext (by simp [polePoint,rimPole])
  target' := Subtype.ext (by simp [polePoint,rimPole])

def gaugePole (f : F n) (a : ℂ) (b : Needle) : C(PolePlane f,Gauge f) :=
  ⟨fun z => (z,a,b),continuous_id.prodMk continuous_const⟩

theorem poleRim_frame_mark (f : F n) (i : Fin (n+2)) {r : ℝ} (hr : 0<r)
    (small : ∀ j, j≠i → r < ‖f.1.val j-f.1.val i‖) (a : ℂ) (b : Needle) (t : unitInterval) :
    (rawFrame (gaugeParams f (gaugePole f a b (poleRim f i hr small t))) i.succ).val =
      (Pulse.unit t)⁻¹^2 *
      (rawFrame (gaugeParams f (gaugePole f a b (polePoint f i hr small))) i.succ).val := by
  change (f.2 i.succ).val * (-b.val / (f.1.val i-(f.1.val i+(r:ℂ)*Pulse.unit t))^2) =
    _ * ((f.2 i.succ).val * (-b.val / (f.1.val i-(f.1.val i+(r:ℂ)))^2))
  have hp : Pulse.unit t ≠ 0 := Complex.exp_ne_zero _
  have hz : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [show f.1.val i-(f.1.val i+(r:ℂ)*Pulse.unit t) = -((r:ℂ)*Pulse.unit t) by ring,
      show f.1.val i-(f.1.val i+(r:ℂ)) = -(r:ℂ) by ring]
  field_simp [hp,hz]
  <;> ring

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
