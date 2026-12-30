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

public import Mathlib.Tactic.LinearCombination
public import LeanK6.Rigidity.Cohomology.Sphere.GaugeOnBraids
public import LeanK6.Rigidity.Cohomology.Geometry.MerAccess

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Set Atlas Atlas.PathClasses Atlas.Punctures Geo.Latitude Geo.Petal
open ColoredDisk ColoredDisk.FramedLifts RealCuts
open scoped Classical
set_option maxHeartbeats 950000

variable {n : ℕ}

abbrev StartF (n : ℕ) := norm (startPoint (n+3))
abbrev StartPole (n : ℕ) := (startPlaneHomeo n) (startSlits n).upper

def poleChange (w : Gauge (StartF n)) (stem : Path w.1 (StartPole n)) :
    FundamentalGroup (plane (startMark n)) (startSlits n).upper ≃*
      FundamentalGroup (PolePlane (StartF n)) w.1 :=
  (SNC.pushHomeo (startPlaneHomeo n) rfl).trans (PointCollisions.back stem)

def poleFactor (w : Gauge (StartF n)) (stem : Path w.1 (StartPole n)) :
    FundamentalGroup (plane (startMark n)) (startSlits n).upper →*
      FundamentalGroup (Gauge (StartF n)) w :=
  ((PathClasses.prod w.1 w.2).toMonoidHom.comp
    (MonoidHom.inl _ _)).comp (poleChange w stem).toMonoidHom

def needleScale (b : Needle) : Needle ≃ₜ Needle where
  toFun z := ⟨(-Complex.I*b.val)*z.val, mul_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) b.property) z.property⟩
  invFun z := ⟨z.val/(-Complex.I*b.val),div_ne_zero z.property
    (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) b.property)⟩
  left_inv z := Subtype.ext (mul_div_cancel_left₀ _ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) b.property))
  right_inv z := Subtype.ext (mul_div_cancel₀ _ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) b.property))
  continuous_toFun := (continuous_const.mul continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.div_const _).subtype_mk _

theorem needleScale_base (b : Needle) : needleScale b one.upper = b := by
  apply Subtype.ext
  change -Complex.I*b.val*Complex.I=b.val
  linear_combination -b.val*Complex.I_sq

def needleFactor (w : Gauge (StartF n)) : Frame →* FundamentalGroup (Gauge (StartF n)) w :=
  (((PathClasses.prod w.1 w.2).toMonoidHom.comp (MonoidHom.inr _ _)).comp
    ((PathClasses.prod w.2.1 w.2.2).toMonoidHom.comp (MonoidHom.inr _ _))).comp
      (SNC.pushHomeo (needleScale w.2.2) (needleScale_base _)).toMonoidHom

theorem needleFactor_rotation (w : Gauge (StartF n)) :
    needleFactor w Punctures.rotation = PathClasses.loop (rigidGaugeLoop _ w) := by
  obtain ⟨H⟩ := expAtI_positive
  rw [rotation_door]
  change needleFactor w (loop Block.ringPath) = _
  rw [←PathClasses.hom H]
  unfold needleFactor
  simp only [MonoidHom.comp_apply,MonoidHom.inr_apply]
  change PathClasses.prod w.1 w.2 (1,PathClasses.prod w.2.1 w.2.2
    (1,SNC.pushAt ⟨needleScale w.2.2,(needleScale w.2.2).continuous⟩ (needleScale_base _) (loop expAtI))) = _
  rw [SNC.pushAt_loop,←PathClasses.refl w.2.1,PathClasses.prod_loop,←PathClasses.refl w.1,PathClasses.prod_loop]
  apply congrArg loop
  apply Path.ext
  funext t
  refine Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))
  change -Complex.I*w.2.2.val*(Complex.I*Pulse.unit t)=w.2.2.val*Pulse.unit t
  linear_combination -(w.2.2.val*Pulse.unit t)*Complex.I_sq

def poleGen (n : ℕ) (radius : Fin (n+2) → ℝ) (pos : ∀i,0<radius i)
    (near : ∀ i j, j≠i → radius i < |startMark n j-startMark n i|) (i : Fin (n+2)) :
    FundamentalGroup (plane (startMark n)) (startSlits n).upper :=
  (startSlits n).ring i.succ i.castSucc

theorem poleGen_exponential (n : ℕ) (radius : Fin (n+2) → ℝ) (pos : ∀i,0<radius i)
    (near : ∀ i j, j≠i → radius i < |startMark n j-startMark n i|) (i : Fin (n+2)) :
    poleGen n radius pos near i = PathClasses.loop
      (((upperAccess (startMark n) (startMark_strictMono n) (by omega) i
          (radius i) (pos i) (near i)).trans
        (expMeridian (startMark n) i (radius i) (pos i) (near i))).trans
            (upperAccess (startMark n) (startMark_strictMono n) (by omega) i
              (radius i) (pos i) (near i)).symm) :=
  slit_exp_meridian (startMark n) (startMark_strictMono n) (by omega) i (radius i) (pos i) (near i)

theorem gauge_generated {G : Type} [Group G] (w : Gauge (StartF n)) (stem : Path w.1 (StartPole n))
    (radius : Fin (n+2) → ℝ) (pos : ∀i,0<radius i)
    (near : ∀ i j, j≠i → radius i < |startMark n j-startMark n i|)
    (φ : FundamentalGroup (Gauge (StartF n)) w →* G)
    (pole : ∀ i, φ (poleFactor w stem (poleGen n radius pos near i)) = 1)
    (rigid : φ (PathClasses.loop (rigidGaugeLoop _ w))=1) : ∀ g, φ g = 1 := by
  have pg : ∀ z, φ (poleFactor w stem z) = 1 := by
    have h : Subgroup.closure (Set.range (poleGen n radius pos near))=⊤ := by
      unfold poleGen
      refine eq_top_iff.mpr ?_
      rw [← generated_adjacent (startSlits n),Subgroup.closure_le]
      rintro _ ⟨j,rfl⟩
      change (startSlits n).ring j.castSucc j.succ ∈ _
      have e : (startSlits n).ring j.castSucc j.succ =
          ((startSlits n).ring j.succ j.castSucc)⁻¹ := by
        rw [Slits.ring,Slits.ring,←PathClasses.symm,Path.trans_symm,Path.symm_symm]
      rw [e]
      exact Subgroup.inv_mem _ (Subgroup.subset_closure (Set.mem_range_self j))
    have T : Subgroup.closure (Set.range (poleGen n radius pos near)) ≤
      (φ.comp (poleFactor w stem)).ker := by
      rw [Subgroup.closure_le]
      rintro _ ⟨j,rfl⟩
      exact pole j
    rw [h] at T
    exact fun z => T (Subgroup.mem_top z)
  have rg : ∀ z, φ (needleFactor w z) = 1 := by
    have T : Subgroup.closure ({Punctures.rotation} : Set Frame) ≤ (φ.comp (needleFactor w)).ker := by
      rw [Subgroup.closure_le]
      rintro _ rfl
      change φ (needleFactor w Punctures.rotation) = 1
      rw [needleFactor_rotation]
      exact rigid
    rw [wind_generated] at T
    exact fun z => T (Subgroup.mem_top z)
  intro g
  obtain ⟨⟨v,u⟩,rfl⟩ := (PathClasses.prod w.1 w.2).surjective g
  obtain ⟨⟨a,b⟩,rfl⟩ := (PathClasses.prod w.2.1 w.2.2).surjective u
  have a1 : a=1 := by
    obtain ⟨p,rfl⟩ := PathClasses.onto a
    have H : p.Homotopy (Path.refl w.2.1) := by
      let F (u : unitInterval × unitInterval) :=
        (1-(u.1.val:ℂ))*p u.2+(u.1.val:ℂ)*w.2.1
      have live : Continuous F := by
        unfold F
        have h := p.continuous
        fun_prop
      refine {
        toFun := F
        continuous_toFun := live
        map_zero_left := fun t => ?_
        map_one_left := fun t => ?_
        prop' := fun t u h => ?_ }
      · simp [F]
      · simp [F]
      · rcases h with rfl | h
        · simp [F,Path.source]; ring
        · change u=1 at h
          subst u
          simp [F,Path.target]; ring
    exact (PathClasses.hom H).trans (PathClasses.refl _)
  subst a
  obtain ⟨c,rfl⟩ := (poleChange w stem).surjective v
  obtain ⟨d,rfl⟩ := (SNC.pushHomeo (needleScale w.2.2) (needleScale_base _)).surjective b
  have e : PathClasses.prod w.1 w.2
      (poleChange w stem c, PathClasses.prod w.2.1 w.2.2
        (1,(SNC.pushHomeo (needleScale w.2.2) (needleScale_base _)) d)) =
      poleFactor w stem c * needleFactor w d := by
    change _ = PathClasses.prod w.1 w.2 (poleChange w stem c,1) *
      PathClasses.prod w.1 w.2 (1,PathClasses.prod w.2.1 w.2.2
        (1,(SNC.pushHomeo (needleScale w.2.2) (needleScale_base _)) d))
    rw [← (PathClasses.prod w.1 w.2).map_mul]
    simp
  rw [e,map_mul,pg,rg,mul_one]

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
