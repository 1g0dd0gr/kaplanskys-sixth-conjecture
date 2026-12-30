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

public import LeanK6.Moduli.MarkedSpheres.Normal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Tree
variable {C : Tree m} [NeZero r] {V : C.Node} {x : Stable m r}

def orientationRoot (r : ℕ) [NeZero r] (i j : Fin m) : ℂ :=
  (IsAlgClosed.exists_pow_nat_eq (sign i j : ℂ) (NeZero.pos r)).choose

theorem orientation_pow (i j : Fin m) :
    orientationRoot r i j ^ r = (sign i j : ℂ) :=
  (IsAlgClosed.exists_pow_nat_eq _ (NeZero.pos r)).choose_spec

theorem orientation_ne (r : ℕ) [NeZero r] (i j : Fin m) : orientationRoot r i j ≠ 0 :=
  fun z => (sign i j).ne_zero (by rw [← orientation_pow (r:=r),z,zero_pow (NeZero.ne r)])

def Axis.signRoot (A : Axis V) (r : ℕ) [NeZero r] : ℂ :=
  orientationRoot r A.i A.j / orientationRoot r A.i A.k

theorem Axis.signRoot_pow (A : Axis V) :
    A.signRoot r ^ r = ((sign A.i A.j / sign A.i A.k : ℂˣ) : ℂ) := by
  rw [signRoot,div_pow,orientation_pow,orientation_pow,Units.val_div_eq_div_val]

def Axis.parameter (A : Axis V) (x : Stable m r) : ℂ :=
  A.signRoot r * value (x.val A.i A.j A.k)

def Axis.normal (A : Axis V) (q : Curves m) : ℂ := value (q.coords A.i A.j A.k)

theorem Axis.finite_at (A : Axis V) (h : x ∈ C.vicinity) :
    x.val A.i A.j A.k ≠ OnePoint.infty :=
  mem_vicinity.mp h _ _ A.above.ne _ (by
    rw [A.above.join_eq]
    exact (C.parent_above V).1 A.below.right)

theorem Axis.continuous (A : Axis V) (h : x ∈ C.vicinity) :
    ContinuousAt (A.parameter (r:=r)) x :=
  continuousAt_const.mul ((value_continuousAt (A.finite_at h)).comp (f:=fun z : Stable m r => z.val A.i A.j A.k)
    (coord_continuous A.i A.j A.k).continuousAt)

theorem Axis.power (A : Axis V) (h : x ∈ C.vicinity) :
    A.parameter x ^ r = A.normal (forget x) := by
  rw [parameter,mul_pow,signRoot_pow,normal,coords_forget,project,
    ← coe_value (A.finite_at h),power_coe,scale_coe]
  rfl

theorem Axis.normal_zero (A : Axis V) (h : x ∈ C.vicinity) :
    A.normal (forget x) = 0 ↔ V.val.val ∈ (reconstruct x).vertices := by
  change C.Contraction (reconstruct x) at h
  have g := (reconstruct x).fork A.above.ne
  have hj := h.lift A.above ((C.parent_above V).1 A.below.right)
  rw [normal,coords_forget,← reconstruct_coord x,g.finite hj,← h.retained V A]
  change normalize _ _ _ _ = 0 ↔ _
  rw [normalize,div_eq_zero_iff,sub_eq_zero,sub_eq_zero,or_iff_left (Ne.symm g.split),eq_comm]

theorem Axis.vanishes (A : Axis V) (h : x ∈ C.vicinity) :
    A.parameter x = 0 ↔ V.val.val ∈ (reconstruct x).vertices := by
  rw [← A.normal_zero h,← A.power h,pow_eq_zero_iff (NeZero.ne r)]

theorem Axis.rotate_parameter (A : Axis V) (h : x ∈ C.vicinity) (w : C.Weights r) :
    A.parameter (rotate (C.install r w) x) =
      (w.1 V.val / w.1 (C.parent V)).val.val * A.parameter x := by
  simp only [parameter,rotate,move,value_scale _ (A.finite_at h),install_edge w A.below,
    install_edge w A.above]
  rw [mul_left_comm]
  rfl

def parameters (C : Tree m) (x : Stable m r) (V : C.Node) : ℂ := (axis V).parameter x

def normals (C : Tree m) (q : Curves m) (V : C.Node) : ℂ := (axis V).normal q

theorem parameters_action (hm : 2 ≤ m) (h : x ∈ C.vicinity) (w : C.Weights r) (V : C.Node) :
    C.parameters (rotate (C.install r w) x) V =
      ((C.roots r hm w).2 V).val.val * C.parameters x V := by
  rw [smoothing]
  exact (axis V).rotate_parameter h w

end Tree

end LeanK6.Divisibility.Moduli
end
