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

public import LeanK6.Rigidity.Cohomology.Sphere.GaugeGenerate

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
variable (w : Gauge (StartF n)) (stem : Path w.1 (StartPole n))
  (radius : Fin (n+2) → ℝ) (pos : ∀i,0<radius i)
  (near : ∀ i j, j≠i → radius i < |startMark n j-startMark n i|) (i : Fin (n+2))

abbrev slitStem := upperAccess (startMark n) (startMark_strictMono n) (by omega) i
  (radius i) (pos i) (near i)
abbrev slitLoop := expMeridian (startMark n) i (radius i) (pos i) (near i)
abbrev polarStem := stem.trans ((slitStem radius pos near i).map (startPlaneHomeo n).continuous)
abbrev polarLoop := (slitLoop radius pos near i).map (startPlaneHomeo n).continuous

theorem poleFactor_path : poleFactor w stem (poleGen n radius pos near i) =
    PathClasses.loop ((((polarStem w stem radius pos near i).trans
      (polarLoop radius pos near i)).trans (polarStem w stem radius pos near i).symm).prod
        (Path.refl w.2)) := by
  let A := slitStem radius pos near i
  let B := slitLoop radius pos near i
  let F := startPlaneHomeo n
  unfold poleFactor
  rw [poleGen_exponential]
  change PathClasses.prod w.1 w.2
    (PointCollisions.back stem (SNC.pushAt ⟨F,F.continuous⟩ (rfl : F (startSlits n).upper = StartPole n)
      (loop ((A.trans B).trans A.symm))),1) = _
  rw [SNC.pushAt_loop,Path.map_trans,Path.map_trans,←Path.map_symm]
  have e : (((A.map F.continuous).trans (B.map F.continuous)).trans
      (A.map F.continuous).symm).cast rfl rfl =
      ((A.map F.continuous).trans (B.map F.continuous)).trans (A.map F.continuous).symm :=
    Path.ext (funext fun _ => rfl)
  rw [e,PointCollisions.back_loop,PointCollisions.around_join]
  change PathClasses.prod w.1 w.2 (loop _,1) = _
  rw [←PathClasses.refl w.2,PathClasses.prod_loop]

theorem startMark_norm_diff (j k : Fin (n+2)) :
    ‖(StartF n).1.val j-(StartF n).1.val k‖ = |startMark n j-startMark n k| := by
  rw [show (StartF n).1.val j=(startMark n j:ℂ) from startMark_coe j,
    show (StartF n).1.val k=(startMark n k:ℂ) from startMark_coe k,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]

theorem chosenRadii (n : ℕ) : ∃ (radius : Fin (n+2) → ℝ), (∀i,0<radius i) ∧
    ∀ i j, j≠i → 2*radius i < |startMark n j-startMark n i| := by
  let a (_ : unitInterval) (j : Fin (n+2)) := (StartF n).1.val j
  obtain ⟨r,hr,sep⟩ := PoleMotion.uniform_separation a continuous_const
    (fun _ => (StartF n).1.property.1)
  refine ⟨fun _ => r/3,fun _ => by positivity,fun i j h => ?_⟩
  have H := sep 0 j i h
  change r ≤ dist ((StartF n).1.val j) ((StartF n).1.val i) at H
  rw [dist_eq_norm,startMark_norm_diff] at H
  linarith


end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids Atlas Atlas.PathClasses Geo.Latitude
open Geo.Petal
open ColoredDisk ColoredDisk.FramedLifts Geo.Rotate
open scoped unitInterval Classical
set_option maxHeartbeats 1350000

variable {n : ℕ}

def gaugeAffine (f : F n) : C(Gauge f, Ordered (n+3)) :=
  ⟨fun v => (gaugeHomeo f v).val,continuous_subtypeVal.comp (gaugeHomeo f).continuous⟩

def gaugeBare (f : F n) : C(Gauge f, Conf (n+3)) :=
  ⟨fun v => (gaugeAffine f v).1,continuous_fst.comp (gaugeAffine f).continuous⟩

def gaugePoints (f : F n) : C(Gauge f, Points (n+3)) :=
  (pointsMap _).comp (gaugeBare f)

def atStartGauge (n : ℕ) : Gauge (StartF n) :=
  (gaugeHomeo (StartF n)).symm ⟨startPoint (n+3),rfl⟩

theorem atStartGauge_affine (n : ℕ) : gaugeAffine (StartF n) (atStartGauge n) = startPoint (n+3) :=
  congrArg Subtype.val ((gaugeHomeo (StartF n)).apply_symm_apply _)

theorem atStartGauge_points (n : ℕ) : gaugePoints (StartF n) (atStartGauge n) = q (origin (n+3)) := by
  change q (gaugeAffine _ (atStartGauge n)).1 = _
  rw [atStartGauge_affine]

open LeanK6.PeriodMaps.Puncture.Forget in
theorem gauge_whole_artin (f : F n) (w : Gauge f)
    (stem : Path (q (origin (n+3))) (gaugePoints f w)) :
    (identification (n+3)).e (loop ((stem.trans
      ((rigidGaugeLoop f w).map (gaugePoints f).continuous)).trans stem.symm)) =
        (twist (n+3) 0 (n+3))⁻¹ := by
  obtain ⟨r,hr,y,hy⟩ := wholePlane_cell w.2.1 (gaugeBare f w)
  have eq : (rigidGaugeLoop f w).map (gaugePoints f).continuous =
      ((rigid Finset.univ w.2.1 y).map (full (n+3)).cont).cast
        (congrArg q hy).symm (congrArg q hy).symm := by
    apply Path.ext
    funext t
    change q ((gaugeBare f) (rigidGauge f w t)) = q (rigid Finset.univ w.2.1 y t)
    apply congrArg q
    apply Subtype.ext
    funext i
    change raw (gaugeParams f (rigidGauge f w t)) i = _
    have ep : (positiveCircle t : ℂ) = Pulse.unit t := by
      rw [positiveCircle_val]
      unfold Pulse.unit Pulse.arg
      congr 1
      push_cast
      ring
    rw [rigidGauge_point,rigid_position,coordinate,ite_eq_left (Finset.mem_univ i),hy,ep]
    rfl
  let A := Sheet.atlas (n+3)
  obtain ⟨g,hg⟩ := rigid_transport Finset.univ w.2.1 hr y
  have H : A.T ((rigid Finset.univ w.2.1 y).map (full (n+3)).cont) = twist (n+3) 0 (n+3) := by
    simp only [Finset.card_univ,Fintype.card_fin] at hg
    rw [hg,(full_central g).symm.eq,mul_assoc,mul_inv_cancel,mul_one]
  have h : A.T ((rigidGaugeLoop f w).map (gaugePoints f).continuous) =
      A.T ((rigid Finset.univ w.2.1 y).map (full (n+3)).cont) :=
    PointCollisions.same_transport _ _ (fun t => congrFun (congrArg DFunLike.coe eq) t)
  change A.holonomy _ (loop ((stem.trans _).trans stem.symm)) = _
  rw [A.stem_holonomy,A.holonomy_loop,h,H]
  have he := ((full_central (A.T stem)).inv_left).eq
  rw [←he,mul_assoc,mul_inv_cancel,mul_one]

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids Atlas Atlas.PathClasses Geo.Latitude Geo.Petal
open ColoredDisk ColoredDisk.FramedLifts Geo.Rotate RealCuts
open scoped unitInterval Classical
variable {n : ℕ}

theorem expPos_complex (t : I) :
    (positiveCircle t : ℂ) = Pulse.unit t := by
  rw [positiveCircle_val]
  unfold Pulse.unit Pulse.arg
  congr 1
  push_cast
  ring

theorem gaugePoleFactor_artin
    (stem : Path (atStartGauge n).1 (StartPole n))
    (radius : Fin (n+2) → ℝ) (pos : ∀i,0<radius i)
    (far : ∀ i j, j≠i → 2*radius i < |startMark n j-startMark n i|) (i : Fin (n+2)) :
    ∃ g : Disk (n+3), (identification (n+3)).e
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
  let F := gaugePoints (StartF n)
  let E : Gauge (StartF n) := frozenGauge (StartF n) i e hn hfar w.2.1 w.2.2 1
  have p (t : I) : (β t,w.2) = frozenGauge (StartF n) i e hn hfar w.2.1 w.2.2 (positiveCircle t) := by
    refine Prod.ext ?_ (by rfl)
    apply Subtype.ext
    change (expMeridian (startMark n) i (radius i) (pos i) (near i) t).val =
      (StartF n).1.val i+e*(positiveCircle t).val
    rw [expMeridian_value,startMark_coe,expPos_complex]
  have hbase : F (β 0,w.2) = q (freezeSlice (StartF n) i e hn hfar w.2.1 w.2.2 0 1) := by
    have b0 := p 0
    rw [positiveCircle.source] at b0
    change F (β 0,w.2) = _
    rw [b0]
    exact congrArg q (freezeSlice_actual (StartF n) i e hn hfar w.2.1 w.2.2 1).symm
  have hstart := atStartGauge_points n
  let S : Path (q (origin (n+3))) (q (freezeSlice (StartF n) i e hn hfar w.2.1 w.2.2 0 1)) :=
    ((α.prod (Path.refl w.2)).map F.continuous).cast hstart.symm
      (by simpa only [Path.source] using! hbase.symm)
  have same : ((β.prod (Path.refl w.2)).map F.continuous).cast
      (by simpa only [Path.source] using! hbase.symm)
      (by simpa only [Path.source] using! hbase.symm) =
      (freezeTrack (StartF n) i e hn hfar w.2.1 w.2.2 0).map (full _).cont := by
    apply Path.ext
    funext t
    change F (β t,w.2) = _
    rw [p t]
    exact congrArg q (freezeSlice_actual (StartF n) i e hn hfar w.2.1 w.2.2
      (positiveCircle t)).symm
  have eq : ((((α.trans β).trans α.symm).prod (Path.refl w.2)).map F.continuous).cast
      hstart.symm hstart.symm =
      (S.trans ((freezeTrack (StartF n) i e hn hfar w.2.1 w.2.2 0).map (full _).cont)).trans S.symm := by
    simp only [S,←same]
    -- constants in the product can be split identically at each concatenation.
    have hx : (α.prod (Path.refl w.2)).symm = α.symm.prod (Path.refl w.2) :=
      Path.ext (funext fun _ => rfl)
    rw [← Path.cast_symm,Path.map_symm,hx,← Path.cast_trans,← Path.cast_trans,←Path.map_trans,
      ←Path.map_trans,Path.trans_prod_eq_prod_trans,Path.trans_prod_eq_prod_trans,
      Path.refl_trans_refl,Path.refl_trans_refl]
  rw [poleFactor_path,SNC.pushAt_loop]
  change ∃g, (identification _).e (loop ((((α.trans β).trans α.symm).prod (Path.refl w.2)).map
    F.continuous |>.cast hstart.symm hstart.symm)) = _
  rw [eq]
  exact pole_artin (StartF n) i e hn hfar w.2.1 w.2.2 S

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Atlas Atlas.PathClasses Geo.Latitude
open ColoredDisk ColoredDisk.FramedLifts
open scoped Classical

variable (n : ℕ)

def gaugeOrderedHom :
    FundamentalGroup (Gauge (StartF n)) (atStartGauge n) →*
      FundamentalGroup (Ordered (n+3)) (startPoint (n+3)) :=
  SNC.pushAt (gaugeAffine (StartF n)) (atStartGauge_affine n)

theorem ordered_fibre_loop (b : Path (startPoint (n+3)) (startPoint (n+3)))
    (h : ∀t,norm (b t) = StartF n) : ∃ z, gaugeOrderedHom n z = PathClasses.loop b := by
  let I := gaugeHomeo (StartF n)
  let u : Path (atStartGauge n) (atStartGauge n) :=
    ⟨⟨fun t => I.symm ⟨b t,h t⟩,I.symm.continuous.comp (b.continuous.subtype_mk _)⟩,
      congrArg I.symm (Subtype.ext b.source),congrArg I.symm (Subtype.ext b.target)⟩
  refine ⟨loop u,?_⟩
  rw [gaugeOrderedHom,SNC.pushAt_loop]
  congr 1
  apply Path.ext
  funext t
  change (I (I.symm ⟨b t,h t⟩)).val = b t
  rw [I.apply_symm_apply]

theorem ordered_fibre_killed {G : Type} [Group G]
    (ρ : FundamentalGroup (Ordered (n+3)) (startPoint (n+3)) →* G)
    (stem : Path (atStartGauge n).1 (StartPole n))
    (radius : Fin (n+2) → ℝ) (pos : ∀i,0<radius i)
    (near : ∀i j,j≠i → radius i < |RealCuts.startMark n j-RealCuts.startMark n i|)
    (pole : ∀i, ρ (gaugeOrderedHom n (poleFactor (atStartGauge n) stem
      (poleGen n radius pos near i)))=1)
    (rigid : ρ (gaugeOrderedHom n (loop (rigidGaugeLoop _ (atStartGauge n)))) = 1) :
    ∀ b : Path (startPoint (n+3)) (startPoint (n+3)),
      (∀t,norm (b t) = StartF n) → ρ (loop b) = 1 := by
  intro b h
  obtain ⟨z,hz⟩ := ordered_fibre_loop n b h
  rw [←hz]
  exact gauge_generated (atStartGauge n) stem radius pos near (ρ.comp (gaugeOrderedHom n)) pole rigid z

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
