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

public import LeanK6.Rigidity.Cohomology.Sphere.PuncturedChart

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval

namespace FramedMotion


namespace Punctured

variable {m : ℕ}

def unpoint (z u : ℂ) (P : Fin m → ℂ) : Fin (m+1) → ℂ :=
  Fin.cases z fun i => z + u / P i

def unneedle (u : ℂ) (P W : Fin m → ℂ) : Fin (m+1) → ℂ :=
  Fin.cases u fun i => -u * W i / P i ^ 2

theorem unpoint_injective {z u : ℂ} {P : Fin m → ℂ} (hu : u ≠ 0) (hP : Function.Injective P)
    (hp : ∀ i, P i ≠ 0) : Function.Injective (unpoint z u P) := by
  intro i j h
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · rename_i j
    exact (div_ne_zero hu (hp j) (add_left_cancel (show z + u/P j = z + 0 by
      rw [add_zero]; exact h.symm))).elim
  · rename_i i
    exact (div_ne_zero hu (hp i) (add_left_cancel (show z + u/P i = z + 0 by
      rw [add_zero]; exact h))).elim
  rename_i i j
  change z + u/P i = z + u/P j at h
  have e := (div_eq_div_iff (hp i) (hp j)).mp (add_left_cancel h)
  exact congrArg Fin.succ (hP (mul_left_cancel₀ hu e).symm)

theorem unneedle_ne {u : ℂ} {P W : Fin m → ℂ} (hu : u ≠ 0)
    (hp : ∀ i, P i ≠ 0) (hw : ∀ i, W i ≠ 0) (j : Fin (m+1)) : unneedle u P W j ≠ 0 := by
  cases j using Fin.cases with
  | zero => exact hu
  | succ i => exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hu) (hw i)) (pow_ne_zero _ (hp i))

variable (z u : ℂ) (P W : Fin m → ℂ)
  (hu : u ≠ 0) (hP : Function.Injective P) (hp : ∀ i, P i ≠ 0) (hw : ∀ i, W i ≠ 0)

def assemble : Ordered (m+1) :=
  (⟨unpoint z u P,unpoint_injective hu hP hp⟩,
    fun i => ⟨unneedle u P W i,unneedle_ne hu hp hw i⟩)

theorem assemble_point (i : Fin m) : point (assemble z u P W hu hP hp hw) i = P i := by
  change u / (z + u / P i - z) = P i
  rw [add_sub_cancel_left]
  field_simp [hp]

theorem assemble_needle (i : Fin m) : needle (assemble z u P W hu hP hp hw) i = W i := by
  change -u * (-u * W i / P i ^ 2) / (z + u / P i - z)^2 = W i
  rw [add_sub_cancel_left]
  field_simp [hp]

theorem assemble_eq (x : Ordered (m+1)) (hz : z = center x 0) (ht : u = tangent x 0)
    (h : ∀ i, P i = point x i) (h' : ∀ i, W i = needle x i) :
    assemble z u P W hu hP hp hw = x := by
  refine Prod.ext (Subtype.ext (funext fun i => ?_))
    (funext fun i => Subtype.ext ?_)
  · cases i using Fin.cases with
    | zero => exact hz
    | succ i =>
      change z + u/P i = center x i.succ
      rw [hz,ht,h,point,div_div_cancel₀ (tangent_ne _ _),displacement,add_sub_cancel]
  cases i using Fin.cases with
  | zero => exact ht
  | succ i =>
    change -u * W i / P i ^ 2 = tangent x i.succ
    rw [ht,h,h',point,needle]
    field_simp [tangent_ne,displacement_ne]

theorem assemble_cont {S : Type*} [TopologicalSpace S] {z u : S → ℂ} {P W : S → Fin m → ℂ}
    (hu : ∀ s, u s ≠ 0) (hP : ∀ s, Function.Injective (P s)) (hp : ∀ s i, P s i ≠ 0)
    (hw : ∀ s i, W s i ≠ 0) (cz : Continuous z) (cu : Continuous u)
    (cp : ∀ i, Continuous fun s => P s i) (cw : ∀ i, Continuous fun s => W s i) :
    Continuous (fun s => assemble (z s) (u s) (P s) (W s) (hu s) (hP s) (hp s) (hw s)) := by
  refine ((continuous_pi fun i => ?_).subtype_mk _).prodMk
    (continuous_pi fun i => Continuous.subtype_mk ?_ _)
  · cases i using Fin.cases with
    | zero => exact cz
    | succ i => exact cz.add (cu.div (cp i) fun s => hp s i)
  cases i using Fin.cases with
  | zero => exact cu
  | succ i => exact (cu.neg.mul (cw i)).div ((cp i).pow 2) fun s => pow_ne_zero _ (hp s i)

end Punctured


end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
