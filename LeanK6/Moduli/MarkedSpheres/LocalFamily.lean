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

public import LeanK6.Moduli.MarkedSpheres.Equivalent

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace RootCurve

variable {Y : Type*} [TopologicalSpace Y]

structure Family (m r : ℕ) (Y : Type*) [TopologicalSpace Y] where
  atPoint : Y → RootCurve m r
  tree : Tree m
  fixed : ∀ y, (atPoint y).tree = tree
  base : Continuous fun y => (atPoint y).base
  coeff : ∀ k, Continuous fun y => ((atPoint y).coeff k : ℂ)
  sections : ∀ k, Continuous fun y => (atPoint y).sectionVal k

namespace Family
variable (F : Family m r Y) (hm : 2 ≤ m) {C : Tree m}

theorem mem (y : Y) : (F.atPoint y).base ∈ F.tree.locus := by
  rw [← F.fixed y]
  exact (F.atPoint y).mem

def factor (hm : 2 ≤ m) (C : Tree m) (k : Index m) (y : Y) : ℂ :=
  changeAt hm F.tree C (F.atPoint y).base k * ((F.atPoint y).coeff k : ℂ)

theorem factor_ne (k : Index m) {y : Y} (h : (F.atPoint y).base ∈ C.locus) :
    F.factor hm C k y ≠ 0 :=
  mul_ne_zero (change_ne hm (F.mem y) h k) ((F.atPoint y).coeff k).ne_zero

theorem factor_continuous (k : Index m) {y : Y} (h : (F.atPoint y).base ∈ C.locus) :
    ContinuousAt (F.factor hm C k) y :=
  ((change_continuous hm (F.mem y) h k).comp
    (f:=fun t => (F.atPoint t).base) F.base.continuousAt).mul (F.coeff k).continuousAt

variable [NeZero r]

theorem near_power {y : Y} (h : (F.atPoint y).base ∈ C.locus) (k : Index m) :
    ∃ t : Y → ℂ, ∀ᶠ z in 𝓝 y,
      ContinuousAt t z ∧ t z ≠ 0 ∧ t z ^ r = F.factor hm C k z := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (F.factor hm C k y) (NeZero.pos r)
  have ne : w ≠ 0 := fun e => F.factor_ne hm k h (by rw [← hw,e,zero_pow (NeZero.ne r)])
  obtain ⟨e,he,mem,nz,reg⟩ := exists_branch r ne
  have t : F.factor hm C k y ∈ e.target := (he w).trans hw ▸ e.map_source mem
  refine ⟨e.symm ∘ F.factor hm C k,?_⟩
  filter_upwards [(F.factor_continuous hm k h).preimage_mem_nhds (e.open_target.mem_nhds t),
    F.base.continuousAt.preimage_mem_nhds (C.locus_open.mem_nhds h)] with z hz a
  exact ⟨(e.continuousAt_symm hz).comp (f:=F.factor hm C k) (F.factor_continuous hm k a),
    fun b => nz (b ▸ e.map_target hz),(he _).symm.trans (e.right_inv hz)⟩

omit [NeZero r] in
theorem normalize {y : Y} (h : (F.atPoint y).base ∈ C.locus) {k : Index m} {t : ℂ}
    (p : t ^ r = F.factor hm C k y) :
    (t * (F.atPoint y).sectionVal k) ^ r = sectionAt C (F.atPoint y).base k := by
  rw [mul_pow,p,factor,mul_assoc,(F.atPoint y).power,F.fixed y,change_section hm (F.mem y) h]

end Family
end RootCurve

end LeanK6.Divisibility.Moduli
end
