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

public import LeanK6.Rigidity.AnnularTwists.FramePush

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

theorem carry (x y : Conf m) (v : Frames m) :
    ∃ A : Ambient, Smooth.Diffeo A ∧ AffineAt (x,v) (y,v) A ∧
      ∀ i, x.val i = y.val i → ∀ᶠ w : TwoSphere in 𝓝 ↑(x.val i), A w = w := by
  let a := (PathConnectedSpace.joined x y).somePath.prod (Path.refl v)
  obtain ⟨B,_,_⟩ := DiskIsotopy.exists_trail a
  have h := (Pushed.disk B).finish
  refine ⟨_,B.diffeo 1,h,fun i e => ?_⟩
  have k : ∀ᶠ w : ℂ in 𝓝 (x.val i), B.sphere 1 w = (w : TwoSphere) := by
    filter_upwards [h i] with w hw
    rw [hw]
    apply congrArg OnePoint.some
    change y.val i + ((v i).val / (v i).val) * (w-x.val i) = w
    rw [div_self (v i).property,one_mul,← e,add_sub_cancel]
  obtain ⟨V,hV,ho,hx⟩ := _root_.mem_nhds_iff.mp k
  filter_upwards [(OnePoint.isOpenMap_coe V ho).mem_nhds (mem_image_of_mem _ hx)]
  rintro _ ⟨w,hw,rfl⟩
  exact hV hw

theorem chart_conf (z : Fin m → TwoSphere) (hz : Function.Injective z)
    (p : ℂ) (hp : (p : TwoSphere) ∉ range z) :
    ∃ x : Conf m, ∀ i, (x.val i : TwoSphere) = Punctured.window p 1 one_ne_zero (z i) := by
  let J := Punctured.window p 1 one_ne_zero
  have h (i : Fin m) : J (z i) ≠ ∞ :=
    fun e => hp ⟨i,J.injective (e.trans (Punctured.window_at _ _ _).symm)⟩
  choose x hx using fun i => OnePoint.ne_infty_iff_exists.mp (h i)
  exact ⟨⟨x,fun i j e => hz (J.injective (((hx i).symm.trans
    (congrArg OnePoint.some e)).trans (hx j)))⟩,hx⟩

theorem carry_sphere (z w : Fin m → TwoSphere) (hz : Function.Injective z)
    (hw : Function.Injective w) :
    ∃ A : Ambient, Smooth.Diffeo A ∧ (∀ i, A (z i) = w i) ∧
      ∀ i, z i = w i → ∀ᶠ a in 𝓝 (z i), A a = a := by
  obtain ⟨p,hp⟩ := (((finite_range z).union (finite_range w)).preimage
    (OnePoint.coe_injective (X:=ℂ)).injOn).exists_notMem
  let J := Punctured.window p 1 one_ne_zero
  obtain ⟨x,hx⟩ := chart_conf z hz p (fun h => hp (Or.inl h))
  obtain ⟨y,hy⟩ := chart_conf w hw p (fun h => hp (Or.inr h))
  obtain ⟨A,hA,hxy,hfix⟩ := carry x y (startPoint m).2
  have hJ : Smooth.Diffeo J := Smooth.inversion_diffeo.comp (Smooth.relative_diffeo _ _ _)
  refine ⟨J⁻¹*(A*J),hJ.inv.comp (hA.comp hJ),?_,?_⟩
  · intro i
    apply J.symm_apply_eq.mpr
    change A (J (z i)) = J (w i)
    exact ((congrArg A (hx i).symm).trans (hxy.mark i)).trans (hy i)
  intro i hi
  have e := hfix i (OnePoint.coe_injective ((hx i).trans ((congrArg J hi).trans (hy i).symm)))
  rw [hx i] at e
  filter_upwards [(J.continuous.continuousAt (x:=z i)).tendsto.eventually e] with a ha
  exact J.symm_apply_eq.mpr ha

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
