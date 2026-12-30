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

public import LeanK6.Rigidity.Cohomology.Sphere.SNCRigid
public import LeanK6.Rigidity.Cohomology.Sphere.GaugeLoops
public import LeanK6.Rigidity.FramedBraids.Split
public import LeanK6.Rigidity.Cohomology.Sphere.SlitMeridians
public import LeanK6.Rigidity.Cohomology.Sphere.ChartAxis

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Geo.Latitude Rotate ColoredDisk.FramedLifts
open scoped unitInterval Classical

variable {m : ℕ}

theorem diagonal_edge {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (p : Path x x) (q : Path y y) :
    (p.prod q).Homotopic (((p.prod (Path.refl y)).trans ((Path.refl x).prod q))) := by
  symm
  rw [Path.trans_prod_eq_prod_trans]
  exact ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.transRefl p) (Path.Homotopy.reflTrans q)⟩

theorem positiveCircle_inverse (t : I) : (positiveCircle t)⁻¹ = positiveCircle (unitInterval.symm t) := by
  change (Circle.exp (2*Real.pi*t.val))⁻¹ = Circle.exp (2*Real.pi*(1-t.val))
  rw [← Circle.exp_neg]
  rw [show -(2*Real.pi*t.val) = 2*Real.pi*(1-t.val) - (2*Real.pi) by ring,
    sub_eq_add_neg,Circle.exp_add,Circle.exp_neg,Circle.exp_two_pi,inv_one,mul_one]

def mixedRotate (S : Finset (Fin m)) (c : ℂ) {r : ℝ}
    (x : Cell (regions S c r)) : C(Circle × Circle, Conf m) where
  toFun w := affineConfig (w.1⁻¹ : Circle) (c-(w.1⁻¹:Circle).val*c)
    (w.1⁻¹:Circle).coe_ne_zero (rotated S c w.2 x)
  continuous_toFun := by
    have h₁ : Continuous (fun w : Circle × Circle => (w.1⁻¹:Circle).val) :=
      by simpa only [Circle.coe_inv] using!
        (continuous_subtypeVal.comp (continuous_fst : Continuous (Prod.fst : Circle × Circle → Circle))).inv₀
          (fun w => w.1.coe_ne_zero)
    have h₂ := (atConfig S c x).continuous.comp (continuous_snd : Continuous (Prod.snd : Circle × Circle → Circle))
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_const.sub (h₁.mul continuous_const)).add
      (h₁.mul ((continuous_apply i).comp (continuous_subtypeVal.comp h₂)))

theorem mixed_one (S : Finset (Fin m)) (c : ℂ) {r : ℝ}
    (x : Cell (regions S c r)) : mixedRotate S c x (1,1) = x.val := by
  apply Subtype.ext
  funext i
  change c-( (1:Circle)⁻¹).val*c+((1:Circle)⁻¹).val*(rotated S c 1 x).val i = x.val.val i
  rw [rotated_one,inv_one,Circle.coe_one]
  ring

abbrev mixedLoop (S : Finset (Fin m)) (c : ℂ) {r : ℝ}
    (x : Cell (regions S c r)) (p : Path (1:Circle) 1) :=
  (p.prod p).map (mixedRotate S c x).continuous |>.cast
    (mixed_one S c x).symm (mixed_one S c x).symm

theorem mixedRotate_val (S : Finset (Fin m)) (c : ℂ) {r : ℝ}
    (x : Cell (regions S c r)) (u v : Circle) (i : Fin m) :
    (mixedRotate S c x (u,v)).val i =
      if i ∈ S then c + (u⁻¹:Circle).val * v.val * (x.val.val i-c)
        else c + (u⁻¹:Circle).val * (x.val.val i-c) := by
  change c-(u⁻¹:Circle).val*c + (u⁻¹:Circle).val*coordinate S c v x.val i = _
  by_cases h : i ∈ S
  · rw [coordinate,ite_eq_left h,ite_eq_left h]
    ring
  · rw [coordinate,ite_eq_right h,ite_eq_right h]
    ring

theorem mixedLoop_val (S : Finset (Fin m)) (c : ℂ) {r : ℝ}
    (x : Cell (regions S c r)) (t : I) (i : Fin m) :
    (mixedLoop S c x positiveCircle t).val i =
     if i ∈ S then x.val.val i else c + ((positiveCircle t)⁻¹).val * (x.val.val i-c) := by
  change (mixedRotate S c x (positiveCircle t,positiveCircle t)).val i = _
  rw [mixedRotate_val]
  by_cases h : i∈S
  · simp only [ite_eq_left h]
    rw [← Circle.coe_mul,inv_mul_cancel]
    change c+1*(x.val.val i-c) = x.val.val i
    ring
  · simp [h]

theorem mixedLoop_split (S : Finset (Fin m)) (c : ℂ) {r R : ℝ}
    (x : Cell (regions S c r)) (y : Cell (regions (Finset.univ : Finset (Fin m)) c R))
    (hy : y.val=x.val) :
    (mixedLoop S c x positiveCircle).Homotopic
      ((rigid Finset.univ c y).symm.cast hy.symm hy.symm |>.trans (rigid S c x)) := by
  let F := mixedRotate S c x
  let p := positiveCircle
  have e := ColoredDisk.FramedLifts.cast_hom (mixed_one S c x).symm (mixed_one S c x).symm
    ((diagonal_edge p p).map F)
  have eq : (((p.prod (Path.refl (1:Circle))).trans ((Path.refl (1:Circle)).prod p)).map
      F.continuous).cast (mixed_one S c x).symm (mixed_one S c x).symm =
      ((rigid Finset.univ c y).symm.cast hy.symm hy.symm).trans (rigid S c x) := by
    have left : ((p.prod (Path.refl (1:Circle))).map F.continuous).cast
        (mixed_one S c x).symm (mixed_one S c x).symm =
        ((rigid Finset.univ c y).symm.cast hy.symm hy.symm) := by
      apply Path.ext
      funext t
      apply Subtype.ext
      funext i
      change (mixedRotate S c x (positiveCircle t,1)).val i =
        (rigid Finset.univ c y (unitInterval.symm t)).val i
      rw [mixedRotate_val,rigid_position,coordinate,ite_eq_left (Finset.mem_univ i),hy,←positiveCircle_inverse]
      by_cases h : i∈S <;> simp [h]
    have right : (((Path.refl (1:Circle)).prod p).map F.continuous).cast
        (mixed_one S c x).symm (mixed_one S c x).symm = rigid S c x := by
      apply Path.ext
      funext t
      apply Subtype.ext
      funext i
      change (mixedRotate S c x (1,positiveCircle t)).val i = _
      rw [mixedRotate_val,rigid_position,coordinate]
      by_cases h : i∈S <;> simp [h]
    rw [Path.map_trans, Path.cast_trans _ _ _ (mixed_one S c x).symm _, left,right]
  rw [eq] at e
  exact e

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart



noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Geo.Latitude Geo.Petal

variable {n : ℕ} (f : F n) (i : Fin (n+2)) {r : ℝ} (hr : 0<r)
  (small : ∀ j, j≠i → r < ‖f.1.val j-f.1.val i‖) (a : ℂ) (b : Needle)

def movingGaugePole (t : unitInterval) : Gauge f :=
  gaugePole f a b (poleRim f i hr small t)

def startGaugePole : Gauge f := gaugePole f a b (polePoint f i hr small)

def poleFrameLoop (j : Fin (n+3)) :
    Path (rawFrame (gaugeParams f (startGaugePole f i hr small a b)) j)
      (rawFrame (gaugeParams f (startGaugePole f i hr small a b)) j) :=
  (poleRim f i hr small).map ((continuous_apply j).comp
    (rawFrame_cont.comp
      ((((continuous_const.prodMk (continuous_subtypeVal.comp continuous_fst)).subtype_mk _).prodMk
        continuous_snd).comp (gaugePole f a b).continuous)))

theorem poleFrame_zero : poleFrameLoop f i hr small a b 0 = Path.refl _ := by
  apply Path.ext
  funext t
  rfl

def offDen (j : Fin (n+2)) (s t : unitInterval) : ℂ :=
  f.1.val j-f.1.val i-((1-s.val:ℝ):ℂ)*(r:ℂ)*Pulse.unit t

include hr small in
theorem offDen_ne (j : Fin (n+2)) (hj : j≠i) (s t : unitInterval) :
    offDen f i (r:=r) j s t ≠ 0 := by
  intro e
  have h : f.1.val j-f.1.val i = ((1-s.val:ℝ):ℂ)*(r:ℂ)*Pulse.unit t :=
    sub_eq_zero.mp e
  have len := congrArg (fun z : ℂ => ‖z‖) h
  rw [norm_mul,norm_mul,Pulse.unit_norm,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr,abs_of_nonneg (sub_nonneg.mpr s.property.2)] at len
  have u := small j hj
  nlinarith [s.property.1]

theorem offDen_cont (j : Fin (n+2)) :
    Continuous (fun w : unitInterval × unitInterval => offDen f i (r:=r) j w.1 w.2) := by
  unfold offDen
  have h := Pulse.unit_cont
  fun_prop

def frameRenormalized (j : Fin (n+2)) (hj : j≠i) (s t : unitInterval) : Needle :=
  ⟨(poleFrameLoop f i hr small a b j.succ 0).val *
    (offDen f i (r:=r) j s 0 / offDen f i (r:=r) j s t)^2,
    mul_ne_zero (poleFrameLoop f i hr small a b j.succ 0).property
      (pow_ne_zero _ (div_ne_zero (offDen_ne f i hr small j hj s 0) (offDen_ne f i hr small j hj s t)))⟩

theorem frameRenorm_start (j : Fin (n+2)) (hj : j≠i) (t : unitInterval) :
    frameRenormalized f i hr small a b j hj 0 t = poleFrameLoop f i hr small a b j.succ t := by
  apply Subtype.ext
  change ((f.2 j.succ).val * (-b.val/(f.1.val j-(f.1.val i+(r:ℂ)*Pulse.unit 0))^2)) *
    (offDen f i (r:=r) j 0 0 / offDen f i (r:=r) j 0 t)^2 =
    (f.2 j.succ).val * (-b.val/(f.1.val j-(f.1.val i+(r:ℂ)*Pulse.unit t))^2)
  have e (t : unitInterval) : (f.1.val j-(f.1.val i+(r:ℂ)*Pulse.unit t)) =
      offDen f i (r:=r) j 0 t := by
    simp [offDen]
    ring
  rw [e 0,e t]
  field_simp [offDen_ne f i hr small j hj 0 t,offDen_ne f i hr small j hj 0 0]
  <;> ring

theorem poleFrame_off (j : Fin (n+2)) (hj : j≠i) :
    (poleFrameLoop f i hr small a b j.succ).Homotopic (Path.refl _) := by
  let D := offDen f i (r:=r) j
  have dcont := offDen_cont f i (r:=r) j
  have live : Continuous (fun w : unitInterval × unitInterval =>
      frameRenormalized f i hr small a b j hj w.1 w.2) := by
    apply Continuous.subtype_mk
    exact continuous_const.mul (((dcont.comp (continuous_fst.prodMk continuous_const)).div₀
      dcont (fun w => offDen_ne f i hr small j hj w.1 w.2)).pow 2)
  have b0 (s : unitInterval) : frameRenormalized f i hr small a b j hj s 0 =
      rawFrame (gaugeParams f (startGaugePole f i hr small a b)) j.succ := by
    apply Subtype.ext
    change _ * (D s 0 / D s 0)^2 = (rawFrame _ j.succ).val
    rw [div_self (offDen_ne f i hr small j hj s 0),one_pow,mul_one]
    exact congrArg Subtype.val (poleFrameLoop f i hr small a b j.succ).source
  refine ⟨{toFun := fun w => frameRenormalized f i hr small a b j hj w.1 w.2
           continuous_toFun := live
           map_zero_left := frameRenorm_start f i hr small a b j hj
           map_one_left := fun t => ?_
           prop' := fun s t h => ?_}⟩
  · have d (t : unitInterval) : D 1 t = D 1 0 := by simp [D,offDen]
    have e : frameRenormalized f i hr small a b j hj 1 t =
        frameRenormalized f i hr small a b j hj 1 0 := by
      apply Subtype.ext
      change _ * (D 1 0 / D 1 t)^2 = _ * (D 1 0 / D 1 0)^2
      rw [d t]
    exact e.trans (b0 1)
  · rcases h with e | e
    · subst t
      exact (b0 s).trans (poleFrameLoop f i hr small a b j.succ).source.symm
    · have d : D s 1 = D s 0 := by simp [D,offDen]
      change t=1 at e
      subst t
      apply Subtype.ext
      change _ * (D s 0 / D s 1)^2 = (poleFrameLoop f i hr small a b j.succ 1).val
      rw [d,div_self (offDen_ne f i hr small j hj s 0),one_pow,mul_one,Path.source,Path.target]

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart


noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.RealCuts
open Set Atlas Atlas.PathClasses Atlas.Punctures Geo.Latitude Geo.Latitude.Ramification
open scoped Classical

variable {m : ℕ} (a : Fin m → ℝ) (ord : StrictMono a) (hm : 0<m) (i : Fin m)
  (r : ℝ) (hr : 0<r) (small : ∀ j, j≠i → r < |a j-a i|)

theorem squeeze_unit {z : ℂ} (h : ‖z‖=1) : squeeze z = z := by simp [squeeze,h]

abbrev unitAtI : Path one.upper one.upper :=
  ((unitLoop.map Parameter.rotate_cont).cast Parameter.rotate_base.symm Parameter.rotate_base.symm)

theorem unitAtI_norm (t : unitInterval) : ‖(unitAtI t).val‖ = 1 := by
  change ‖Complex.I * (bead (Block.ringPath t)).val‖ = 1
  rw [norm_mul,Complex.norm_I,one_mul]
  exact Circle.norm_coe _

abbrev roundMeridian : Path (place a i r hr small one.upper) (place a i r hr small one.upper) :=
  unitAtI.map (place a i r hr small).continuous

theorem roundMeridian_value (t : unitInterval) :
    (roundMeridian a i r hr small t).val = (a i:ℂ)+(r:ℂ)*(unitAtI t).val := by
  change scalePole a i r (unitAtI t).val = _
  rw [scalePole,squeeze_unit (unitAtI_norm t)]

theorem slit_round_meridian :
    (slits a ord hm).ring i.succ i.castSucc =
      PathClasses.loop (((upperAccess a ord hm i r hr small).trans
        (roundMeridian a i r hr small)).trans (upperAccess a ord hm i r hr small).symm) := by
  rw [slit_meridian a ord hm i r hr small]
  apply PathClasses.hom
  have H := (Parameter.radial_homotopy Block.ringPath).map (place a i r hr small)
  exact ((Path.Homotopy.refl _).hcomp H).hcomp (Path.Homotopy.refl _)

theorem generated_round_meridians (radius : Fin m → ℝ) (pos : ∀i,0<radius i)
    (near : ∀ i j, j≠i → radius i < |a j-a i|) :
    Subgroup.closure (Set.range (fun i => PathClasses.loop
      (((upperAccess a ord hm i (radius i) (pos i) (near i)).trans
        (roundMeridian a i (radius i) (pos i) (near i))).trans
          (upperAccess a ord hm i (radius i) (pos i) (near i)).symm))) = ⊤ := by
  have E (i : Fin m) := slit_round_meridian a ord hm i (radius i) (pos i) (near i)
  simp_rw [← E]
  refine eq_top_iff.mpr ?_
  rw [← (generated_adjacent (slits a ord hm)),Subgroup.closure_le]
  rintro _ ⟨i,rfl⟩
  have p : (slits a ord hm).ring i.succ i.castSucc ∈
      Subgroup.closure (Set.range (fun i : Fin m => (slits a ord hm).ring i.succ i.castSucc)) :=
    Subgroup.subset_closure (Set.mem_range_self i)
  have e : (slits a ord hm).ring i.castSucc i.succ =
      ((slits a ord hm).ring i.succ i.castSucc)⁻¹ := by
    rw [Slits.ring,Slits.ring,←PathClasses.symm,Path.trans_symm,Path.symm_symm]
  change (slits a ord hm).ring i.castSucc i.succ ∈ _
  rw [e]
  exact Subgroup.inv_mem _ p

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.RealCuts
