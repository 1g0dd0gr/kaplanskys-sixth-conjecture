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

public import LeanK6.Rigidity.AnnularTwists.Move

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 7800
set_option maxRecDepth 5600

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval OnePoint

variable {m : ℕ}

def addEnds (u v : TwoSphere) (x : Ordered m) : Fin (m+2) → TwoSphere :=
  Fin.cons u (Fin.cons v (fun i => (center x i : TwoSphere)))

theorem ends_inj {u v : TwoSphere} {x : Ordered m} (e : u ≠ v)
    (hu : ∀ i, (center x i : TwoSphere) ≠ u) (hv : ∀ i, (center x i : TwoSphere) ≠ v) :
    Function.Injective (addEnds u v x) := by
  refine Fin.cons_injective_iff.mpr ⟨?_,Fin.cons_injective_iff.mpr ⟨?_,?_⟩⟩
  · rintro ⟨i,hi⟩
    cases i using Fin.cases with
    | zero => exact e hi.symm
    | succ i => exact hu i hi
  · rintro ⟨i,hi⟩
    exact hv i hi
  intro i j h
  exact x.1.property (OnePoint.coe_injective h)

theorem Collar.poles (A : Collar) {x : Ordered m} (hx : A.Avoids x)
    {w : ℂ} (hw : w ∉ range (center x)) :
    ∃ R : Ambient, Smooth.Diffeo R ∧ AffineAt x x R ∧ R A.left = (w : TwoSphere) ∧
      R A.right = ∞ := by
  have h₁ : Function.Injective (addEnds A.left A.right x) :=
    ends_inj A.separated (fun i h => hx i ⟨_,Collar.left_mem,h.symm⟩)
      (fun i h => hx i ⟨_,Collar.right_mem,h.symm⟩)
  have h₂ : Function.Injective (addEnds w ∞ x) :=
    ends_inj (OnePoint.coe_ne_infty _) (fun i h => hw ⟨i,OnePoint.coe_injective h⟩)
      (fun _ => OnePoint.coe_ne_infty _)
  obtain ⟨R,hR,t,k⟩ := carry_sphere _ _ h₁ h₂
  refine ⟨R,hR,?_,t 0,t (Fin.succ 0)⟩
  intro i
  have a : ∀ᶠ z in 𝓝 (center x i : TwoSphere), R z = z := k i.succ.succ rfl
  filter_upwards [OnePoint.continuous_coe.continuousAt.tendsto.eventually a] with z hz
  rw [germ_refl]
  exact hz

def shift (w : ℂ) : Ambient := (Punctured.relative w 1 one_ne_zero).onePointCongr

theorem shift_at (w : ℂ) : shift w w = ((0 : ℂ) : TwoSphere) := by
  change ((↑((w-w)/1) : TwoSphere)) = _
  rw [sub_self,zero_div]

theorem shift_frames (x : Ordered m) (w : ℂ) : ∃ y : Ordered m, AffineAt x y (shift w) := by
  let y : Ordered m := (⟨fun i => center x i - w,fun _ _ h => x.1.property (sub_left_inj.mp h)⟩,x.2)
  refine ⟨y,fun i => Eventually.of_forall (fun z => ?_)⟩
  change ((↑((z-w)/1) : TwoSphere)) = ↑(center x i-w+(tangent x i/tangent x i)*(z-center x i))
  rw [OnePoint.coe_eq_coe,div_self (tangent_ne x i),div_one,one_mul]
  ring

theorem Collar.normalize (A : Collar) {x : Ordered m} (hx : A.Avoids x) :
    ∃ (T : Ambient) (y : Ordered m), Smooth.Diffeo T ∧ AffineAt x y T ∧
      T A.left = ((0:ℂ):TwoSphere) ∧ T A.right = ∞ := by
  obtain ⟨w,hw⟩ := (finite_range (center x)).exists_notMem
  obtain ⟨R,hR,a,u,v⟩ := A.poles hx hw
  obtain ⟨y,hy⟩ := shift_frames x w
  refine ⟨shift w * R,y,(Smooth.relative_diffeo _ _ _).comp hR,hy.product a,?_,?_⟩
  · rw [Homeomorph.mul_apply,u,shift_at]
  rw [Homeomorph.mul_apply,v]
  rfl

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
