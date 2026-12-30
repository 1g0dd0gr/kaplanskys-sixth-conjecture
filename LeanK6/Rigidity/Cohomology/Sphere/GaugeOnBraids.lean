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

public import LeanK6.Rigidity.Cohomology.Sphere.GaugePeripheral
public import LeanK6.Rigidity.Cohomology.Sphere.Central

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids
open Geo.Latitude Rotate Atlas Atlas.PathClasses ColoredDisk ColoredDisk.FramedLifts
open scoped unitInterval Classical

variable {n : ℕ} (f : F n) (i : Fin (n+2)) (e : ℂ)
  (hn : e ≠ 0) (far : ∀ j,j≠i → 2*‖e‖ < ‖f.1.val j-f.1.val i‖)
  (a : ℂ) (b : Needle)

def freezeSlice (s : I) : C(Circle, Conf (n+3)) :=
  (frozen f i e hn far a b).comp ⟨fun u => (s,u),continuous_const.prodMk continuous_id⟩

def freezeTrack (s : I) : Path (freezeSlice f i e hn far a b s 1) (freezeSlice f i e hn far a b s 1) :=
  positiveCircle.map (freezeSlice f i e hn far a b s).continuous

def freezeHom : ContinuousMap.Homotopy
    ((pointsMap (n+3)).comp (freezeSlice f i e hn far a b 0))
    ((pointsMap (n+3)).comp (freezeSlice f i e hn far a b 1)) where
  toFun x := q (frozen f i e hn far a b x)
  continuous_toFun := (full _).cont.comp (frozen f i e hn far a b).continuous
  map_zero_left _ := rfl
  map_one_left _ := rfl

def frozenGauge (u : Circle) : Gauge f :=
  (⟨f.1.val i+e*u.val,fun j h => frozenDen_ne f i e hn far 0 u j
    (by rw [frozen_atStart,←h,sub_self])⟩,a,b)

theorem frozenGauge_cont : Continuous (frozenGauge f i e hn far a b) :=
  ((continuous_const.add (continuous_const.mul continuous_subtypeVal)).subtype_mk _).prodMk continuous_const

theorem freezeSlice_actual (u : Circle) :
    freezeSlice f i e hn far a b 0 u = (affine (gaugeParams f (frozenGauge f i e hn far a b u))).1 := by
  apply Subtype.ext
  funext j
  induction j using Fin.cases with
  | zero => rfl
  | succ j =>
    change a+b.val/frozenDen f i e 0 u j =
      a+b.val/(f.1.val j-(f.1.val i+e*u.val))
    rw [frozen_atStart]

def gaugePoleTrack : Path (frozenGauge f i e hn far a b 1) (frozenGauge f i e hn far a b 1) :=
  positiveCircle.map (frozenGauge_cont f i e hn far a b)

theorem gaugePoleTrack_bare (t : I) :
    (affine (gaugeParams f (gaugePoleTrack f i e hn far a b t))).1 =
      freezeTrack f i e hn far a b 0 t :=
  (freezeSlice_actual f i e hn far a b (positiveCircle t)).symm

open LeanK6.PeriodMaps.Puncture.Forget in
theorem pole_artin (stem : Path (q (origin (n+3))) (q (freezeSlice f i e hn far a b 0 1))) :
    ∃ g : Disk (n+3),
      (identification (n+3)).e (loop ((stem.trans
        ((freezeTrack f i e hn far a b 0).map (full (n+3)).cont)).trans stem.symm)) =
        g * (twist (n+3) 0 (n+2))⁻¹ * g⁻¹ * twist (n+3) 0 (n+3) := by
  let A := Sheet.atlas (n+3)
  let H := freezeHom f i e hn far a b
  let k := A.T (movingStem H 1)
  have h := moving_holonomy H A 1 (PathClasses.loop positiveCircle)
  change (A.T (positiveCircle.map ((pointsMap (n+3)).comp (freezeSlice f i e hn far a b 0)).continuous))⁻¹ =
    k * (A.T (positiveCircle.map ((pointsMap (n+3)).comp (freezeSlice f i e hn far a b 1)).continuous))⁻¹ * k⁻¹ at h
  have comp (s : I) :
      A.T (positiveCircle.map ((pointsMap (n+3)).comp (freezeSlice f i e hn far a b s)).continuous) =
        A.T ((freezeTrack f i e hn far a b s).map (full (n+3)).cont) :=
    PointCollisions.same_transport _ _ (fun _ => rfl)
  rw [comp 0,comp 1] at h
  have ct : freezeTrack f i e hn far a b 1 = frozenLoop f i e hn far a b := rfl
  rw [ct] at h
  obtain ⟨R,hR,y,hy,⟨J⟩⟩ := frozen_split f i e hn far a b
  have T := congrArg Inv.inv (congrArg (A.holonomy (q (frozenBase f i e hn far a b)))
    (PathClasses.hom (J.map (pointsMap (n+3)))))
  simp only [A.holonomy_loop,inv_inv] at T
  have Tw (p : Path (frozenBase f i e hn far a b) (frozenBase f i e hn far a b)) :
      p.map (pointsMap (n+3)).continuous = p.map (full (n+3)).cont := rfl
  rw [Tw,Tw,Path.map_trans] at T
  rw [A.read_trans] at T
  have eq : A.T (((rigid _ a y).symm.cast hy.symm hy.symm).map (full (n+3)).cont) =
      A.T ((rigid _ a y).symm.map (full (n+3)).cont) :=
    PointCollisions.same_transport _ _ (fun _ => rfl)
  rw [eq,←Path.map_symm,A.read_symm] at T
  obtain ⟨j,hj⟩ := rigid_transport (freezeInside i) a (freezeRadius_pos e hn b)
    (frozenCell f i e hn far a b)
  obtain ⟨z,hz⟩ := rigid_transport Finset.univ a hR y
  have hz' : A.T ((rigid Finset.univ a y).map (full (n+3)).cont) = twist (n+3) 0 (n+3) := by
    simp only [Finset.card_univ,Fintype.card_fin] at hz
    rw [hz,(full_central z).symm.eq,mul_assoc,mul_inv_cancel,mul_one]
  have hc : (freezeInside i).card = n+2 := by
    simp [freezeInside,Finset.card_erase_of_mem (Finset.mem_univ i.succ)]
  rw [hz',hj,hc] at T
  refine ⟨A.T stem*k*j,?_⟩
  change A.holonomy (q (origin (n+3))) (loop ((stem.trans
    ((freezeTrack f i e hn far a b 0).map (full (n+3)).cont)).trans stem.symm)) = _
  rw [A.stem_holonomy,A.holonomy_loop,h,T]
  let U := twist (n+3) 0 (n+3)
  let V := twist (n+3) 0 (n+2)
  let b := A.T stem * k
  calc
    _ = (b * j * V⁻¹ * j⁻¹) * (U * b⁻¹) := by dsimp only [b,U,V]; group
    _ = _ := by rw [(full_central b⁻¹).eq]; dsimp only [b,U,V]; group

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
