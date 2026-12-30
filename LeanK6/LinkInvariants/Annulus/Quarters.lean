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

public import LeanK6.LinkInvariants.Annulus.Compression

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Annulus
open SpatialBraid LinkLimit LinkApprox Framing LeanK6.Statements.Links
open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo
open Set Filter Topology Function
open scoped Classical ContDiff Real
variable {m n : ℕ} {g : Equiv.Perm (Fin m)} {b : Travel g} {i j : Fin m}
    {s t u r a d ε : ℝ} {I J C : Type*} {l : Filter I} {D : Type}

theorem smooth_quick (hb : Smooth b) : Smooth (quick b) := smooth_fast hb _

theorem quick_mid (b : Travel g) (i : Fin m) (hs : s ∈ Icc 0 (1/8)) :
    unroll (quick b) i s = unroll b i (8*s) := by
  obtain ⟨l,h⟩ := hs
  rw [← expand_at (quick b) i s 0 (by simpa) (by push_cast; linarith),quick,expand_fast,
      ← expand_at b i (8*s) 0 (by push_cast; linarith) (by push_cast; linarith)]
  simp

theorem quick_after (b : Travel g) (i : Fin m) (hs : s ∈ Icc (1/8) 1) :
    unroll (quick b) i s = (origin m).val (g i) := by
  obtain ⟨l,h⟩ := hs
  rw [← expand_at (quick b) i s 0 (by push_cast; linarith) (by simpa),quick,expand_fast,
    expand,clip_ge (by push_cast; linarith),b.target,zpow_zero]
  rfl

theorem quick_before (b : Travel g) (i : Fin m) (hs : s ∈ Icc (-(1/4)) 0) :
    unroll (quick b) i s = (origin m).val i := by
  have e := unroll_add (quick b) (g.symm i) s 1
  rw [zpow_one,Equiv.apply_symm_apply,Int.cast_one] at e
  rw [← e,quick_after b _ (by constructor <;> linarith [hs.1,hs.2]),Equiv.apply_symm_apply]

def reach (ε : ℝ) (i : Fin m) := Real.exp (ε*i.val)

theorem reach_one (h : 0 < ε) (i : Fin m) : 1 ≤ reach ε i :=
  Real.one_le_exp (by positivity)

theorem reach_mono (h : 0 < ε) : StrictMono (reach (m := m) ε) :=
  fun _ _ e => Real.exp_strictMono (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr e) h)

theorem rad_before (b : Travel g) (ε : ℝ) (i : Fin m) (hs : s ∈ Icc (-(1/4)) 0) :
    rad (quick b) ε i s = reach ε i := by rw [rad,quick_before b _ hs]; rfl

theorem rad_after (b : Travel g) (ε : ℝ) (i : Fin m) (hs : s ∈ Icc (1/8) 1) :
    rad (quick b) ε i s = reach ε (g i) := by rw [rad,quick_after b _ hs]; rfl

abbrev band := Icc (-(1/4) : ℝ) (1/4)
abbrev core := Ioo (-(1/4) : ℝ) (1/4)

theorem angle_mem (hs : s ∈ band) :
    2*π*s ∈ Icc (-(π/2)) (π/2) := by
  constructor <;> nlinarith [hs.1,hs.2,Real.pi_pos]

theorem cosine_pos (hs : s ∈ core) : 0 < Real.cos (2*π*s) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [hs.1,hs.2,Real.pi_pos]

theorem sine_mono : StrictMonoOn (fun t => Real.sin (2*π*t)) band :=
  fun _ x _ y z => Real.strictMonoOn_sin (angle_mem x) (angle_mem y)
    (mul_lt_mul_of_pos_left z (by positivity))

theorem sine_bot : Real.sin (2*π*(-(1/4))) = -1 := by
  rw [show 2*π*(-(1/4)) = -(π/2) by ring, Real.sin_neg, Real.sin_pi_div_two]

theorem sine_top : Real.sin (2*π*(1/4)) = 1 := by
  rw [show 2*π*(1/4) = π/2 by ring, Real.sin_pi_div_two]

theorem cose_bot : Real.cos (2*π*(-(1/4))) = 0 := by
  rw [show 2*π*(-(1/4)) = -(π/2) by ring, Real.cos_neg, Real.cos_pi_div_two]

theorem cose_top : Real.cos (2*π*(1/4)) = 0 := by
  rw [show 2*π*(1/4) = π/2 by ring, Real.cos_pi_div_two]

end LeanK6.Divisibility.Annulus
end

