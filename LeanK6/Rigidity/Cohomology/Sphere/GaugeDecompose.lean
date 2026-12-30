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
public import LeanK6.Rigidity.Cohomology.Sphere.GaugeAssembly
public import LeanK6.Rigidity.Cohomology.Sphere.SNCRigidLabels

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids
open Geo.Latitude Rotate Atlas Atlas.PathClasses ColoredDisk ColoredDisk.FramedLifts
open scoped unitInterval Classical
set_option maxHeartbeats 1600000

variable {n : ℕ} (f : F n) (i : Fin (n+2)) (e : ℂ)
  (hn : e ≠ 0) (far : ∀ j,j≠i → 2*‖e‖ < ‖f.1.val j-f.1.val i‖)
  (a : ℂ) (b : Needle)

def freezeOrderedHom : ContinuousMap.Homotopy
    (freezeSlice f i e hn far a b 0) (freezeSlice f i e hn far a b 1) where
  toFun := frozen f i e hn far a b
  continuous_toFun := (frozen f i e hn far a b).continuous
  map_zero_left _ := rfl
  map_one_left _ := rfl

open LeanK6.PeriodMaps.Puncture.Forget in
theorem pole_artin_tracked
    (stem : Path (origin (n+3)) (freezeSlice f i e hn far a b 0 1)) :
    ∃ g : Disk (n+3), (positions (n+3) g (Fin.last (n+2))) = i.succ ∧
      (identification (n+3)).e (PointCollisions.around (stem.map (full (n+3)).cont)
        ((freezeTrack f i e hn far a b 0).map (full (n+3)).cont)) =
        g * (twist (n+3) 0 (n+2))⁻¹ * g⁻¹ * twist (n+3) 0 (n+3) := by
  let H := freezeOrderedHom f i e hn far a b
  let p := movingStem H 1
  let Q (s : Conf (n+3)) := q s
  let qc : Continuous Q := (full _).cont
  let C := stem.trans p
  have hx : ((p.trans (frozenLoop f i e hn far a b)).trans p.symm).Homotopic
      (freezeTrack f i e hn far a b 0) := moving_conjugate H positiveCircle
  have Cq : C.map qc = (stem.map qc).trans (p.map qc) := Path.map_trans _ _ _
  have E (g : Path (frozenBase f i e hn far a b) (frozenBase f i e hn far a b))
      (hh : (frozenLoop f i e hn far a b).Homotopic g) :
      PointCollisions.around (stem.map qc) ((freezeTrack f i e hn far a b 0).map qc) =
        PointCollisions.around (C.map qc) (g.map qc) := by
    rw [Cq,← PointCollisions.around_join]
    obtain ⟨J⟩ := hx.map ⟨Q,qc⟩
    obtain ⟨J'⟩ := hh.map ⟨Q,qc⟩
    rw [Path.map_trans,Path.map_trans,←Path.map_symm] at J
    unfold PointCollisions.around
    apply PathClasses.hom
    exact ((Path.Homotopy.refl _).hcomp (J.symm.trans
      (((Path.Homotopy.refl _).hcomp J').hcomp (Path.Homotopy.refl _)))).hcomp (Path.Homotopy.refl _)
  obtain ⟨R,hR,y,hy,J⟩ := frozen_split f i e hn far a b
  let S := freezeInside i
  let v := frozenCell f i e hn far a b
  let u := ((rigid Finset.univ a y).symm.cast hy.symm hy.symm)
  let r := rigid S a v
  have T := E (u.trans r) J
  rw [T]
  let C0 : Path (origin (n+3)) y.val := C.cast rfl hy
  have fullRead : (identification (n+3)).e (PointCollisions.around (C.map qc) (u.map qc)) =
      twist (n+3) 0 (n+3) := by
    obtain ⟨j,hj⟩ := rigid_artin_negative Finset.univ a hR y (C0.map qc)
    have eq : PointCollisions.around (C.map qc) (u.map qc) =
        PointCollisions.around (C0.map qc) ((rigid Finset.univ a y).symm.map qc) := by
      unfold PointCollisions.around
      apply congrArg loop
      apply Path.ext
      funext t
      have hc (t : I) : (C.map qc) t = (C0.map qc) t := by simp only [C0,Path.map_coe,Path.cast_coe]
      have hs (t : I) : (C.map qc).symm t = (C0.map qc).symm t := hc (unitInterval.symm t)
      have hu (t : I) : (u.map qc) t = ((rigid Finset.univ a y).symm.map qc) t := by rfl
      simp only [Path.trans_apply]
      split_ifs <;> first | apply hc | apply hs | apply hu
    rw [eq,PointCollisions.around,hj]
    simp only [Finset.card_univ,Fintype.card_fin]
    rw [(full_central j).symm.eq,mul_assoc,mul_inv_cancel,mul_one]
  obtain ⟨g,hg,eq⟩ := rigid_artin_tracked S a (freezeRadius_pos e hn b) v C
  have cardS : S.card = n+2 := by
    simp [S,freezeInside,Finset.card_erase_of_mem (Finset.mem_univ i.succ)]
  have lab : positions (n+3) g (Fin.last (n+2)) = i.succ := by
    have nmem : Fin.last (n+2) ∉ blockSet (n+3) 0 S.card := by
      simp [cardS,blockSet,PointCollisions.inside]
    have h := mt (hg _).mpr nmem
    simpa [S,freezeInside] using! h
  refine ⟨g,lab,?_⟩
  change (identification (n+3)).e (PointCollisions.around (C.map qc) ((u.trans r).map qc)) = _
  rw [Path.map_trans u r qc,←PointCollisions.back_loop,PathClasses.trans (u.map qc) (r.map qc),map_mul,map_mul,
    PointCollisions.back_loop,PointCollisions.back_loop,eq,fullRead,cardS]

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids Atlas Atlas.PathClasses Geo.Latitude Geo.Petal
open ColoredDisk ColoredDisk.FramedLifts Geo.Rotate RealCuts
open scoped unitInterval Classical
variable {n : ℕ}
theorem gaugePoleFactor_artin_tracked
    (stem : Path (atStartGauge n).1 (StartPole n))
    (radius : Fin (n+2) → ℝ) (pos : ∀i,0<radius i)
    (far : ∀ i j, j≠i → 2*radius i < |startMark n j-startMark n i|) (i : Fin (n+2)) :
    ∃ g : Disk (n+3), positions (n+3) g (Fin.last (n+2)) = i.succ ∧
      (identification (n+3)).e
      (SNC.pushAt (gaugePoints (StartF n)) (atStartGauge_points n)
        (poleFactor (atStartGauge n) stem
          (poleGen n radius pos
            (fun j k h => (show radius j < 2*radius j by linarith [pos j]).trans (far j k h)) i))) =
      g * (twist (n+3) 0 (n+2))⁻¹ * g⁻¹ * twist (n+3) 0 (n+3) := by
  let w := atStartGauge n
  let near : ∀ j k, k≠j → radius j < |startMark n k-startMark n j| :=
    fun j k h => (show radius j < 2*radius j by linarith [pos j]).trans (far j k h)
  let e : ℂ := (radius i:ℂ)*Complex.I
  have hn : e ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (pos i).ne') Complex.I_ne_zero
  have hfar (j : Fin (n+2)) (h : j≠i) : 2*‖e‖ < ‖(StartF n).1.val j-(StartF n).1.val i‖ := by
    rw [startMark_norm_diff]
    have he : ‖e‖ = radius i := by
      change ‖(radius i:ℂ)*Complex.I‖ = _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pos i),Complex.norm_I,mul_one]
    rw [he]
    exact far i j h
  let α := polarStem w stem radius pos near i
  let β := polarLoop radius pos near i
  let F := gaugeBare (StartF n)
  let E : Gauge (StartF n) := frozenGauge (StartF n) i e hn hfar w.2.1 w.2.2 1
  have p (t : I) : (β t,w.2) = frozenGauge (StartF n) i e hn hfar w.2.1 w.2.2 (positiveCircle t) := by
    refine Prod.ext ?_ (by rfl)
    apply Subtype.ext
    change (expMeridian (startMark n) i (radius i) (pos i) (near i) t).val =
      (StartF n).1.val i+e*(positiveCircle t).val
    rw [expMeridian_value,startMark_coe,expPos_complex]
  have hbase : F (β 0,w.2) = freezeSlice (StartF n) i e hn hfar w.2.1 w.2.2 0 1 := by
    have b0 := p 0
    rw [positiveCircle.source] at b0
    change F (β 0,w.2) = _
    rw [b0]
    exact (freezeSlice_actual (StartF n) i e hn hfar w.2.1 w.2.2 1).symm
  have hstart : F w = origin (n+3) := congrArg Prod.fst (atStartGauge_affine n)
  let S : Path (origin (n+3)) (freezeSlice (StartF n) i e hn hfar w.2.1 w.2.2 0 1) :=
    ((α.prod (Path.refl w.2)).map F.continuous).cast hstart.symm
      (by simpa only [Path.source] using! hbase.symm)
  have same : ((β.prod (Path.refl w.2)).map F.continuous).cast
      (by simpa only [Path.source] using! hbase.symm)
      (by simpa only [Path.source] using! hbase.symm) =
      freezeTrack (StartF n) i e hn hfar w.2.1 w.2.2 0 := by
    apply Path.ext
    funext t
    change F (β t,w.2) = _
    rw [p t]
    exact (freezeSlice_actual (StartF n) i e hn hfar w.2.1 w.2.2 (positiveCircle t)).symm
  have eq : ((((α.trans β).trans α.symm).prod (Path.refl w.2)).map F.continuous).cast
      hstart.symm hstart.symm =
      (S.trans (freezeTrack (StartF n) i e hn hfar w.2.1 w.2.2 0)).trans S.symm := by
    simp only [S,←same]
    -- constants in the product can be split identically at each concatenation.
    have hx : (α.prod (Path.refl w.2)).symm = α.symm.prod (Path.refl w.2) :=
      Path.ext (funext fun _ => rfl)
    rw [← Path.cast_symm,Path.map_symm,hx,← Path.cast_trans,← Path.cast_trans,←Path.map_trans,
      ←Path.map_trans,Path.trans_prod_eq_prod_trans,Path.trans_prod_eq_prod_trans,
      Path.refl_trans_refl,Path.refl_trans_refl]
  rw [poleFactor_path,SNC.pushAt_loop]
  let u := (((α.trans β).trans α.symm).prod (Path.refl w.2))
  have c : ((u.map (gaugePoints (StartF n)).continuous).cast (atStartGauge_points n).symm
      (atStartGauge_points n).symm) =
        (((u.map F.continuous).cast hstart.symm hstart.symm).map (full (n+3)).cont) := by
    apply Path.ext
    rfl
  change ∃g, _ ∧ (identification _).e (loop _) = _
  rw [c,eq,Path.map_trans,Path.map_trans,←Path.map_symm]
  exact pole_artin_tracked (StartF n) i e hn hfar w.2.1 w.2.2 S


end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Atlas Atlas.PathClasses Atlas.Punctures Geo.Latitude Geo.Petal Geo.Latitude.Ramification
open scoped unitInterval

def windingAt (b : Needle) : FundamentalGroup Needle b ≃* Multiplicative ℤ :=
  (SNC.pushHomeo (needleScale b) (needleScale_base b)).symm.trans degree

def needleRotation (b : Needle) : Path b b :=
  (expAtI.map (needleScale b).continuous).cast (needleScale_base b).symm (needleScale_base b).symm

theorem needleRotation_value (b : Needle) (t : I) :
    (needleRotation b t).val = b.val * Pulse.unit t := by
  change -Complex.I*b.val*(Complex.I*Pulse.unit t)=_
  linear_combination -(b.val*Pulse.unit t)*Complex.I_sq

theorem windingAt_rotation (b : Needle) :
    windingAt b (loop (needleRotation b)) = Multiplicative.ofAdd 1 := by
  obtain ⟨H⟩ := expAtI_positive
  have e : PathClasses.loop expAtI = Punctures.rotation := by
    rw [rotation_door]
    exact PathClasses.hom H
  have hz : (SNC.pushHomeo (needleScale b) (needleScale_base b)) (loop expAtI) =
      loop (needleRotation b) := SNC.pushAt_loop ⟨needleScale b,(needleScale b).continuous⟩ _ _
  rw [←hz]
  change degree ((SNC.pushHomeo (needleScale b) (needleScale_base b)).symm
    ((SNC.pushHomeo (needleScale b) (needleScale_base b)) (loop expAtI))) = _
  rw [MulEquiv.symm_apply_apply,e,degree_rotation]

def circleStar : Path star star := needleRotation star

def squaredBack (b : Needle) : Path b b :=
  (((circleStar.symm.map (raise_cont 2)).cast (raise_star 2).symm (raise_star 2).symm).map
    (((continuous_const.mul continuous_subtypeVal).subtype_mk
      (fun z : Needle => mul_ne_zero b.property z.property)) :
       Continuous (fun z : Needle => (⟨b.val*z.val,mul_ne_zero b.property z.property⟩ : Needle)))).cast
      (Subtype.ext (mul_one _)).symm (Subtype.ext (mul_one _)).symm

theorem windingAt_squaredBack (b : Needle) :
    windingAt b (loop (squaredBack b)) = Multiplicative.ofAdd (-2) := by
  let F : C(Needle,Needle) := ⟨fun z => ⟨b.val*z.val,mul_ne_zero b.property z.property⟩,
    (continuous_const.mul continuous_subtypeVal).subtype_mk _⟩
  have e : F star = b := Subtype.ext (mul_one _)
  have comp : (SNC.pushAt F e) (loop circleStar) = loop (needleRotation b) := by
    rw [SNC.pushAt_loop]
    apply congrArg loop
    apply Path.ext
    funext t
    apply Subtype.ext
    change b.val*(needleRotation star t).val=(needleRotation b t).val
    rw [needleRotation_value,needleRotation_value]
    change b.val*(1*Pulse.unit t)=b.val*Pulse.unit t
    rw [one_mul]
  have eq : SNC.pushAt F e
      (SNC.pushAt ⟨raise 2,raise_cont 2⟩ (raise_star 2) (loop circleStar.symm)) =
        loop (squaredBack b) := by
    rw [SNC.pushAt_loop,SNC.pushAt_loop]
    rfl
  rw [←eq]
  rw [show SNC.pushAt ⟨raise 2,raise_cont 2⟩ (raise_star 2) =
    aim (raise_cont 2) (raise_star 2) from rfl,raise_loop,PathClasses.symm,map_pow,map_inv,comp,
    map_pow,map_inv,windingAt_rotation]
  rfl

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Atlas Atlas.PathClasses Atlas.Punctures Geo.Latitude Geo.Petal Geo.Latitude.Ramification
open ColoredDisk ColoredDisk.FramedLifts Geo.Rotate
open scoped unitInterval

variable {n : ℕ}
variable (f : F n) (i : Fin (n+2)) (e : ℂ)
  (hn : e ≠ 0) (far : ∀j,j≠i → 2*‖e‖ < ‖f.1.val j-f.1.val i‖)
  (a : ℂ) (b : Needle)

def gaugeFrame (f : F n) (j : Fin (n+3)) : C(Gauge f, Needle) :=
  ⟨fun x => (gaugeAffine f x).2 j,(continuous_apply j).comp
    (continuous_snd.comp (gaugeAffine f).continuous)⟩

abbrev poleFrameTrack (j : Fin (n+3)) :=
  (gaugePoleTrack f i e hn far a b).map (gaugeFrame f j).continuous

theorem poleFrameTrack_zero :
    poleFrameTrack f i e hn far a b 0 = Path.refl _ := by
  apply Path.ext
  rfl

theorem poleFrameTrack_succ (j : Fin (n+2)) (t : I) :
    (poleFrameTrack f i e hn far a b j.succ t).val =
      (f.2 j.succ).val * (-b.val / frozenDen f i e 0 (positiveCircle t) j ^ 2) := by
  change (f.2 j.succ).val * (-b.val/(f.1.val j-(f.1.val i+e*(positiveCircle t).val))^2) = _
  rw [frozen_atStart]

theorem squaredBack_value (b : Needle) (t : I) :
    (squaredBack b t).val = b.val*(Pulse.unit t)⁻¹^2 := by
  change b.val*((needleRotation star (unitInterval.symm t)).val)^2 = _
  rw [needleRotation_value,←expPos_complex (unitInterval.symm t),←positiveCircle_inverse,Circle.coe_inv,
    expPos_complex]
  change b.val*(1*(Pulse.unit t)⁻¹)^2 = _
  rw [one_mul]

theorem poleFrameTrack_mark :
    poleFrameTrack f i e hn far a b i.succ =
      squaredBack (gaugeFrame f i.succ (frozenGauge f i e hn far a b 1)) := by
  apply Path.ext
  funext t
  apply Subtype.ext
  rw [squaredBack_value,poleFrameTrack_succ]
  have q := poleFrameTrack_succ f i e hn far a b i 0
  rw [Path.source,positiveCircle.source] at q
  rw [q,frozenDen,ite_eq_left rfl,frozenDen,ite_eq_left rfl]
  have u : (positiveCircle t).val ≠ 0 := (positiveCircle t).coe_ne_zero
  rw [←expPos_complex]
  change _ = (f.2 i.succ).val * (-b.val / (-e*(1:ℂ))^2) * _
  field_simp [hn,u]
  <;> ring

def poleFlatFrame (j : Fin (n+2)) (s t : I) : Needle :=
  ⟨(gaugeFrame f j.succ (frozenGauge f i e hn far a b 1)).val *
    (frozenDen f i e s 1 j/frozenDen f i e s (positiveCircle t) j)^2,
    mul_ne_zero (gaugeFrame f j.succ (frozenGauge f i e hn far a b 1)).property
      (pow_ne_zero _ (div_ne_zero (frozenDen_ne f i e hn far s 1 j)
        (frozenDen_ne f i e hn far s (positiveCircle t) j)))⟩

theorem poleFrameTrack_off (j : Fin (n+2)) (hj : j≠i) :
    (poleFrameTrack f i e hn far a b j.succ).Homotopic (Path.refl _) := by
  let z := gaugeFrame f j.succ (frozenGauge f i e hn far a b 1)
  have h (u : Circle) (s : I) := frozenDen_ne f i e hn far s u j
  have hz : z.val = (f.2 j.succ).val * (-b.val/frozenDen f i e 0 1 j^2) := by
    have q := poleFrameTrack_succ f i e hn far a b j 0
    rw [Path.source,positiveCircle.source] at q
    exact q
  have fix0 (s : I) : poleFlatFrame f i e hn far a b j s 0 = z := by
    apply Subtype.ext
    change z.val*(frozenDen f i e s 1 j/frozenDen f i e s (positiveCircle 0) j)^2 = _
    rw [positiveCircle.source,div_self (h 1 s),one_pow,mul_one]
  have fix1 (s : I) : poleFlatFrame f i e hn far a b j s 1 = z := by
    apply Subtype.ext
    change z.val*(frozenDen f i e s 1 j/frozenDen f i e s (positiveCircle 1) j)^2 = _
    rw [positiveCircle.target,div_self (h 1 s),one_pow,mul_one]
  let D := frozenDen_cont f i e j
  refine ⟨{
    toFun := fun w => poleFlatFrame f i e hn far a b j w.1 w.2
    continuous_toFun := ?_
    map_zero_left := fun t => ?_
    map_one_left := fun t => ?_
    prop' := fun s t ht => ?_ }⟩
  · apply Continuous.subtype_mk
    exact continuous_const.mul (((D.comp (continuous_fst.prodMk continuous_const)).div₀
      (D.comp (continuous_fst.prodMk (positiveCircle.continuous.comp continuous_snd)))
      (fun w => h _ _)).pow 2)
  · apply Subtype.ext
    change z.val*(frozenDen f i e 0 1 j / frozenDen f i e 0 (positiveCircle t) j)^2 = _
    rw [hz]
    change _ = (poleFrameTrack f i e hn far a b j.succ t).val
    rw [poleFrameTrack_succ]
    field_simp [h 1 0,h (positiveCircle t) 0]
    <;> ring
  · apply Subtype.ext
    change z.val*(frozenDen f i e 1 1 j / frozenDen f i e 1 (positiveCircle t) j)^2 = z.val
    rw [frozen_end_off f i e _ j hj,frozen_end_off f i e _ j hj,
        div_self (sub_ne_zero.mpr (fun e => hj (f.1.property.1 e))),one_pow,mul_one]
  · rcases ht with rfl | ht
    · exact (fix0 s).trans (poleFrameTrack f i e hn far a b j.succ).source.symm
    · change t=1 at ht
      subst t
      exact (fix1 s).trans (poleFrameTrack f i e hn far a b j.succ).target.symm

theorem winding_poleFrame_mark :
    windingAt _ (loop (poleFrameTrack f i e hn far a b i.succ)) = Multiplicative.ofAdd (-2) := by
  rw [poleFrameTrack_mark,windingAt_squaredBack]

theorem winding_poleFrame_off (j : Fin (n+2)) (hj : j≠i) :
    windingAt _ (loop (poleFrameTrack f i e hn far a b j.succ)) = 1 := by
  obtain ⟨H⟩ := poleFrameTrack_off f i e hn far a b j hj
  rw [PathClasses.hom H,PathClasses.refl,map_one]

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Atlas Atlas.PathClasses Atlas.Punctures Geo.Latitude Geo.Petal
open scoped unitInterval

theorem windingAt_back {u v : Needle} (p : Path u v) (g : FundamentalGroup Needle v) :
    windingAt u (PointCollisions.back p g) = windingAt v g := by
  let F (b : Needle) : C(Needle,Needle) := ⟨needleScale b,(needleScale b).continuous⟩
  let H : ContinuousMap.Homotopy (F u) (F v) := {
    toFun := fun w => needleScale (p w.1) w.2
    continuous_toFun := ((continuous_const.mul (continuous_subtypeVal.comp
      (p.continuous.comp continuous_fst))).mul (continuous_subtypeVal.comp continuous_snd)).subtype_mk _
    map_zero_left := fun z => by rw [p.source]; rfl
    map_one_left := fun z => by rw [p.target]; rfl }
  obtain ⟨l,hl⟩ := (SNC.pushHomeo (needleScale v) (needleScale_base v)).surjective g
  subst g
  obtain ⟨b,rfl⟩ := PathClasses.onto l
  have e (z : Needle) : (SNC.pushHomeo (needleScale z) (needleScale_base z)) (loop b) =
      loop ((b.map (F z).continuous).cast (needleScale_base z).symm (needleScale_base z).symm) :=
    SNC.pushAt_loop (F z) _ _
  have J := moving_conjugate H b
  have hp : (movingStem H one.upper).cast (needleScale_base u).symm (needleScale_base v).symm = p := by
    apply Path.ext
    funext t
    exact needleScale_base (p t)
  have K : PointCollisions.back p ((SNC.pushHomeo (needleScale v) (needleScale_base v)) (loop b)) =
      (SNC.pushHomeo (needleScale u) (needleScale_base u)) (loop b) := by
    rw [e,e,PointCollisions.back_loop,←hp]
    obtain ⟨j⟩ := J
    obtain ⟨c⟩ := ColoredDisk.FramedLifts.cast_hom (needleScale_base u).symm (needleScale_base u).symm ⟨j⟩
    have q : ((((movingStem H one.upper).cast (needleScale_base u).symm (needleScale_base v).symm).trans
        ((b.map (F v).continuous).cast (needleScale_base v).symm (needleScale_base v).symm)).trans
          ((movingStem H one.upper).cast (needleScale_base u).symm (needleScale_base v).symm).symm) =
        (((movingStem H one.upper).trans (b.map (F v).continuous)).trans (movingStem H one.upper).symm).cast
          (needleScale_base u).symm (needleScale_base u).symm := by
      rw [← Path.cast_symm,← Path.cast_trans,← Path.cast_trans]
    apply PathClasses.hom
    rw [q]
    exact c
  rw [K]
  change degree ((SNC.pushHomeo (needleScale u) (needleScale_base u)).symm
    ((SNC.pushHomeo (needleScale u) (needleScale_base u)) (loop b))) =
    degree ((SNC.pushHomeo (needleScale v) (needleScale_base v)).symm
      ((SNC.pushHomeo (needleScale v) (needleScale_base v)) (loop b)))
  rw [MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply]

def rigidFrameLoop {n : ℕ} (f : F n) (w : Gauge f) (j : Fin (n+3)) :=
  (rigidGaugeLoop f w).map (gaugeFrame f j).continuous

theorem winding_rigidFrame {n : ℕ} (f : F n) (w : Gauge f) (j : Fin (n+3)) :
    windingAt _ (loop (rigidFrameLoop f w j)) = Multiplicative.ofAdd 1 := by
  have eq : rigidFrameLoop f w j = needleRotation (gaugeFrame f j w) := by
    apply Path.ext
    funext t
    apply Subtype.ext
    rw [needleRotation_value]
    change (rawFrame (gaugeParams f (rigidGauge f w t)) j).val =
      (rawFrame (gaugeParams f w) j).val * Pulse.unit t
    rw [rigidGauge_frame,mul_comm]
  rw [eq,windingAt_rotation]

theorem windingAt_atOne (g : FundamentalGroup Needle one.upper) :
    windingAt one.upper g = degree g := by
  have eq : needleScale one.upper = Homeomorph.refl _ := by
    ext z
    change -Complex.I*Complex.I*z.val = z.val
    linear_combination -z.val * Complex.I_sq
  have T : SNC.pushHomeo (needleScale one.upper) (needleScale_base _) = .refl _ := by
    apply MulEquiv.ext
    intro z
    obtain ⟨p,rfl⟩ := PathClasses.onto z
    change SNC.pushAt ⟨needleScale one.upper,(needleScale one.upper).continuous⟩ _ (loop p) = _
    rw [SNC.pushAt_loop]
    apply congrArg loop
    apply Path.ext
    funext t
    exact congrFun (congrArg DFunLike.coe eq) (p t)
  simp [windingAt,T]

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Atlas Atlas.PathClasses Atlas.Punctures Geo.Latitude
open LeanK6.ColoredSpheres.Braid DiskBraids ColoredDisk ColoredDisk.FramedLifts
open scoped Classical

variable {α : Type*} (p : List α)

theorem framed_parts_of_ordered (u : Path (startPoint p.length) (startPoint p.length)) :
    ∃(b : DiskBraids.colored p) (z : Torus.Wind (Fin p.length)),
      PathClasses.loop (u.map (FramedLifts.deck p).cont) = braid p b * wind p z ∧
      b = FramedLifts.forget p (PathClasses.loop (u.map (FramedLifts.deck p).cont)) ∧
      ∀ i, z i = degree (loop (u.map ((continuous_apply i).comp continuous_snd))) := by
  let a := u.map continuous_fst
  let f := u.map continuous_snd
  let z (i : Fin p.length) := degree (loop (f.map (continuous_apply i)))
  have F : Torus.group (Fin p.length) z = loop f := by
    change PathClasses.pi (Torus.base (Fin p.length)) (fun i => degree.symm (z i)) = _
    have L : (fun i => degree.symm (z i)) = fun i => loop (f.map (continuous_apply i)) := by
      funext i
      exact degree.symm_apply_apply _
    rw [L,PathClasses.pi_loop]
    apply congrArg loop
    apply Path.ext
    funext t i
    rfl
  have H : PathClasses.loop (u.map (FramedLifts.deck p).cont) = upstairs p (loop a,loop f) := by
    change _ = push (FramedLifts.deck p).cont (startPoint p.length) (PathClasses.prod _ _ (loop a,loop f))
    rw [PathClasses.prod_loop,push_loop]
    congr 1
  have Q : upstairs p (loop a,loop f) = upstairs p (loop a,1)*wind p z := by
    change _ = upstairs p (loop a,1)*upstairs p (1,Torus.group _ z)
    rw [F,←map_mul]
    simp
  let b := artin p (push (Geo.PointCollisions.ccont p) (Geo.origin p.length) (loop a))
  rw [H,Q,upstairs_braid]
  refine ⟨b,z,rfl,?_,fun i => rfl⟩
  rw [map_mul,forget_braid,forget_wind,mul_one]

theorem gaugeFrame_start (n : ℕ) (i : Fin (n+3)) :
    gaugeFrame (StartF n) i (atStartGauge n) = one.upper := by
  change (gaugeAffine (StartF n) (atStartGauge n)).2 i = _
  rw [atStartGauge_affine]

def gaugeWinding (n : ℕ) (z : FundamentalGroup (Gauge (StartF n)) (atStartGauge n)) :
    Torus.Wind (Fin (n+3)) :=
  fun i => degree (SNC.pushAt (gaugeFrame (StartF n) i) (gaugeFrame_start n i) z)

theorem orderedCast_frame {m k : ℕ} (e : m=k) (i : Fin m) (x : Ordered k) :
    ((orderedCast e).symm x).2 i = x.2 (Fin.cast e i) := by cases e; rfl

theorem gaugeFramedParts (h : 3≤p.length)
    (v : FundamentalGroup (Gauge (StartF (p.length-3))) (atStartGauge (p.length-3))) :
    ∃ (b : DiskBraids.colored p) (z : Torus.Wind (Fin p.length)),
      gaugeToFramed p h v = braid p b * wind p z ∧
      b = FramedLifts.forget p (gaugeToFramed p h v) ∧
      ∀i, z i = gaugeWinding (p.length-3) v (Fin.cast (orderedSizeEq p.length h) i) := by
  obtain ⟨u,rfl⟩ := PathClasses.onto v
  let n := p.length-3
  let e := orderedSizeEq p.length h
  let D := (orderedCast e).symm
  let b₀ : Path (startPoint p.length) (startPoint p.length) :=
    ((u.map (gaugeAffine (StartF n)).continuous).map D.continuous).cast
      (by rw [atStartGauge_affine,←orderedCast_start e,(orderedCast e).symm_apply_apply])
      (by rw [atStartGauge_affine,←orderedCast_start e,(orderedCast e).symm_apply_apply])
  have eq : gaugeToFramed p h (loop u) = loop (b₀.map (FramedLifts.deck p).cont) := by
    rw [gaugeToFramed,MonoidHom.comp_apply,gaugeOrderedHom,SNC.pushAt_loop,orderedToFramed,SNC.pushAt_loop]
    rfl
  obtain ⟨b,z,H,F,K⟩ := framed_parts_of_ordered p b₀
  refine ⟨b,z,eq.trans H,F.trans (congrArg (FramedLifts.forget p) eq.symm),fun i => ?_⟩
  rw [K,gaugeWinding,SNC.pushAt_loop]
  congr 2
  apply Path.ext
  funext t
  change (D (gaugeAffine (StartF n) (u t))).2 i = _
  exact orderedCast_frame e i (gaugeAffine (StartF n) (u t))

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Set Atlas Atlas.PathClasses Atlas.Punctures Geo.Latitude Geo.Petal Geo.Rotate RealCuts
open scoped unitInterval Classical

variable {n : ℕ}

theorem gaugeWinding_rigid (j : Fin (n+3)) :
    gaugeWinding n (loop (rigidGaugeLoop _ (atStartGauge n))) j = Multiplicative.ofAdd 1 := by
  let w := atStartGauge n
  let F := gaugeFrame (StartF n) j
  let e := gaugeFrame_start n j
  have w0 := winding_rigidFrame (StartF n) w j
  unfold gaugeWinding
  rw [SNC.pushAt_loop,←windingAt_atOne]
  let l := rigidFrameLoop (StartF n) w j
  let p : Path one.upper (F w) := (Path.refl one.upper).cast rfl e
  have eq : ((l.cast e.symm e.symm).Homotopic ((p.trans l).trans p.symm)) := by
    have h : ((Path.refl one.upper).trans (l.cast e.symm e.symm)).trans
        (Path.refl one.upper) = (p.trans l).trans p.symm := by
      apply Path.ext
      rfl
    rw [← h]
    exact ⟨(Path.Homotopy.reflTrans _).symm.trans (Path.Homotopy.transRefl _).symm⟩
  obtain ⟨H⟩ := eq
  change windingAt _ (loop (l.cast e.symm e.symm)) = _
  rw [PathClasses.hom H,←show PointCollisions.around p l = loop ((p.trans l).trans p.symm) from rfl,
    ←PointCollisions.back_loop,windingAt_back]
  exact w0

theorem gaugeWinding_stem (j : Fin (n+3)) {v : Gauge (StartF n)}
    (p : Path (atStartGauge n) v) (l : Path v v) :
    gaugeWinding n (PointCollisions.around p l) j =
      windingAt _ (loop (l.map (gaugeFrame (StartF n) j).continuous)) := by
  let F := gaugeFrame (StartF n) j
  let e := gaugeFrame_start n j
  let q := (p.map F.continuous).cast e.symm rfl
  unfold gaugeWinding PointCollisions.around
  rw [SNC.pushAt_loop,←windingAt_atOne,Path.map_trans,Path.map_trans,←Path.map_symm]
  have K : (((p.map F.continuous).trans (l.map F.continuous)).trans (p.map F.continuous).symm).cast
      e.symm e.symm = (q.trans (l.map F.continuous)).trans q.symm := by
    apply Path.ext
    rfl
  rw [K]
  change windingAt one.upper (PointCollisions.around q (l.map F.continuous)) = _
  rw [←PointCollisions.back_loop,windingAt_back]

theorem gaugeWinding_pole
    (stem : Path (atStartGauge n).1 (StartPole n))
    (radius : Fin (n+2) → ℝ) (pos : ∀i,0<radius i)
    (far : ∀i j,j≠i → 2*radius i < |startMark n j-startMark n i|)
    (i : Fin (n+2)) (j : Fin (n+3)) :
    gaugeWinding n (poleFactor (atStartGauge n) stem
      (poleGen n radius pos
        (fun j k h => (show radius j < 2*radius j by linarith [pos j]).trans (far j k h)) i)) j =
      if j=i.succ then Multiplicative.ofAdd (-2) else 1 := by
  let w := atStartGauge n
  let near : ∀ j k, k≠j → radius j < |startMark n k-startMark n j| :=
    fun j k h => (show radius j < 2*radius j by linarith [pos j]).trans (far j k h)
  let e : ℂ := (radius i:ℂ)*Complex.I
  have hn : e ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (pos i).ne') Complex.I_ne_zero
  have hfar (j : Fin (n+2)) (h : j≠i) : 2*‖e‖ < ‖(StartF n).1.val j-(StartF n).1.val i‖ := by
    rw [startMark_norm_diff]
    have he : ‖e‖ = radius i := by
      change ‖(radius i:ℂ)*Complex.I‖ = _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pos i),Complex.norm_I,mul_one]
    rw [he]
    exact far i j h
  let α := polarStem w stem radius pos near i
  let β := polarLoop radius pos near i
  let F := gaugeFrame (StartF n) j
  let z := frozenGauge (StartF n) i e hn hfar w.2.1 w.2.2 1
  have p (t : I) : (β t,w.2) = frozenGauge (StartF n) i e hn hfar w.2.1 w.2.2 (positiveCircle t) := by
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    change (expMeridian (startMark n) i (radius i) (pos i) (near i) t).val =
      (StartF n).1.val i+e*(positiveCircle t).val
    rw [expMeridian_value,startMark_coe,expPos_complex]
  have hbase : ((startPlaneHomeo n) ((place (startMark n) i (radius i) (pos i) (near i)) one.upper),w.2) = z := by
    simpa only [Path.source,positiveCircle.source] using! p 0
  let A : Path w z := (α.prod (Path.refl w.2)).cast rfl hbase.symm
  let B := gaugePoleTrack (StartF n) i e hn hfar w.2.1 w.2.2
  have Be : (β.prod (Path.refl w.2)).cast hbase.symm hbase.symm = B := by
    apply Path.ext
    funext t
    exact p t
  have eq : (((α.trans β).trans α.symm).prod (Path.refl w.2)) =
      (A.trans B).trans A.symm := by
    unfold A
    rw [←Be,← Path.cast_symm,← Path.cast_trans,← Path.cast_trans]
    have r : (α.prod (Path.refl w.2)).symm = α.symm.prod (Path.refl w.2) := Path.ext (funext fun _ => rfl)
    rw [r,Path.trans_prod_eq_prod_trans,Path.trans_prod_eq_prod_trans,
      Path.refl_trans_refl,Path.refl_trans_refl]
    rfl
  rw [poleFactor_path]
  change gaugeWinding n (loop (((α.trans β).trans α.symm).prod (Path.refl w.2))) j = _
  rw [eq]
  change gaugeWinding n (PointCollisions.around A B) j = _
  rw [gaugeWinding_stem j A B]
  induction j using Fin.cases with
  | zero =>
    rw [ite_eq_right (Fin.succ_ne_zero i).symm]
    change windingAt _ (loop (poleFrameTrack (StartF n) i e hn hfar w.2.1 w.2.2 0)) = _
    rw [poleFrameTrack_zero,PathClasses.refl,map_one]
  | succ j =>
    by_cases he : j=i
    · subst j
      rw [ite_eq_left rfl]
      exact winding_poleFrame_mark (StartF n) i e hn hfar w.2.1 w.2.2
    · rw [ite_eq_right (fun h => he (Fin.succ_injective _ h))]
      exact winding_poleFrame_off (StartF n) i e hn hfar w.2.1 w.2.2 j he

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids Atlas Atlas.PathClasses Geo.Latitude RealCuts
open ColoredDisk ColoredDisk.FramedLifts
open scoped Classical

theorem diskBySize_twist {m k : ℕ} (e : m=k) (l t : ℕ) :
    diskBySize e (twist m l t) = twist k l t := by cases e; rfl

theorem diskBySize_pos {m k : ℕ} (e : m=k) (g : Disk m) (j : Fin m) :
    positions k (diskBySize e g) (Fin.cast e j) = Fin.cast e (positions m g j) := by
  cases e
  rfl

variable {α : Type*} (p : List α) (h : 3≤p.length)
local notation "N" => (p.length-3)

theorem gaugeToFramed_rigid_decomp :
    ∃ (b : DiskBraids.colored p) (z : Torus.Wind (Fin p.length)),
    gaugeToFramed p h (loop (rigidGaugeLoop _ (atStartGauge N))) = braid p b * wind p z ∧
      b.val = (twist p.length 0 p.length)⁻¹ ∧ ∀j,(z j).toAdd=1 := by
  let R := loop (rigidGaugeLoop (StartF N) (atStartGauge N))
  obtain ⟨b,z,F,H,W⟩ := gaugeFramedParts p h R
  refine ⟨b,z,F,?_,fun j => ?_⟩
  · apply (diskBySize (orderedSizeEq p.length h)).injective
    rw [H,map_inv,diskBySize_twist]
    have t := gaugeToFramed_rigid_artin p h
    have q : p.length = N+3 := orderedSizeEq p.length h
    exact t.trans (congrArg Inv.inv (congrArg (twist (N+3) 0) q.symm))
  · rw [W]
    exact congrArg Multiplicative.toAdd (gaugeWinding_rigid _)

theorem gaugeToFramed_pole_decomp
    (stem : Path (atStartGauge N).1 (StartPole N))
    (radius : Fin (N+2) → ℝ) (pos : ∀i,0<radius i)
    (far : ∀i j,j≠i → 2*radius i < |startMark N j-startMark N i|) (i : Fin (N+2)) :
    ∃ (b : DiskBraids.colored p) (z : Torus.Wind (Fin p.length)) (g : Disk p.length) (k : Fin p.length),
      gaugeToFramed p h (poleFactor (atStartGauge N) stem
        (poleGen N radius pos
          (fun j l e => (show radius j < 2*radius j by linarith [pos j]).trans (far j l e)) i)) =
        braid p b * wind p z ∧
      (positions p.length g) ⟨p.length-1,by omega⟩ = k ∧
      b.val = g * (twist p.length 0 (p.length-1))⁻¹ * g⁻¹ * twist p.length 0 p.length ∧
      ∀j,(z j).toAdd = if j=k then -2 else 0 := by
  let e := orderedSizeEq p.length h
  let ν := diskBySize e
  let k := Fin.cast e.symm i.succ
  let near : ∀ j l,l≠j → radius j < |startMark N l-startMark N j| :=
    fun j l e => (show radius j < 2*radius j by linarith [pos j]).trans (far j l e)
  let Z := poleFactor (atStartGauge N) stem (poleGen N radius pos near i)
  obtain ⟨b,z,S,B,W⟩ := gaugeFramedParts p h Z
  obtain ⟨u,hu,eq⟩ := gaugePoleFactor_artin_tracked stem radius pos far i
  let g := ν.symm u
  have vu : ν g = u := ν.apply_symm_apply _
  refine ⟨b,z,g,k,S,?_,?_,fun j => ?_⟩
  · apply (Fin.cast_injective e)
    rw [←diskBySize_pos]
    change positions (N+3) (ν g) (Fin.cast e ⟨p.length-1,by omega⟩) = Fin.cast e k
    rw [vu]
    have E : Fin.cast e ⟨p.length-1,by omega⟩ = Fin.last (N+2) := by
      apply Fin.ext
      change p.length-1 = N+2
      omega
    rw [E,hu]
    simp [k]
  · apply ν.injective
    have L : p.length-1 = N+2 := by omega
    have E : p.length = N+3 := e
    simp only [map_mul,map_inv]
    rw [vu]
    change diskBySize e b.val = u * (diskBySize e (twist p.length 0 (p.length-1)))⁻¹ * u⁻¹ *
      diskBySize e (twist p.length 0 p.length)
    rw [diskBySize_twist,diskBySize_twist,L]
    rw [congrArg (twist (N+3) 0) E]
    rw [B]
    change diskBySize e (uncoloured p (gaugeToFramed p h Z)) = _
    rw [gaugeToFramed_read]
    exact eq
  · rw [W,gaugeWinding_pole stem radius pos far i]
    by_cases E : j=k
    · subst j
      simp [k,e]
    · rw [ite_eq_right E,ite_eq_right]
      · rfl
      · intro f
        apply E
        exact (Fin.cast_injective e) (by simpa [k] using! f)

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
