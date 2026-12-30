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

public import LeanK6.Rigidity.Cohomology.Sphere.GaugeRead
public import LeanK6.Rigidity.FramedBraids.Action

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Atlas Atlas.PathClasses Geo.Latitude
open ColoredDisk ColoredDisk.FramedLifts
open scoped Classical
set_option maxHeartbeats 1400000

def orderedCast {m n : ℕ} (e : m=n) : Ordered m ≃ₜ Ordered n := by cases e; exact Homeomorph.refl _

theorem orderedCast_start {m n : ℕ} (e : m=n) : orderedCast e (startPoint m) = startPoint n := by
  cases e
  rfl

private theorem normalize_cast_iff {m n : ℕ} (e : m=n) (A : ByLength n)
    (x y : Ordered m) :
    ((congrArg ByLength e).mpr A).normalize x = ((congrArg ByLength e).mpr A).normalize y ↔
      A.normalize (orderedCast e x) = A.normalize (orderedCast e y) := by
  cases e
  rfl

def orderedSizeEq (m : ℕ) (h : 3≤m) : m=(m-3)+3 := by omega

theorem byLength_normalize_eq {m : ℕ} (h : 3≤m) (x y : Ordered m) :
    (byLength m h).normalize x = (byLength m h).normalize y ↔
      norm (orderedCast (orderedSizeEq m h) x) = norm (orderedCast (orderedSizeEq m h) y) := by
  unfold byLength
  exact normalize_cast_iff (orderedSizeEq m h) _ x y

variable {α : Type*} (p : List α) (h : 3≤p.length)

def projectAtLength : C(Ordered ((p.length-3)+3),FramedLifts.Space p) :=
  ⟨fun x => FramedLifts.projectFramed p ((orderedCast (orderedSizeEq p.length h)).symm x),
    (FramedLifts.deck p).cont.comp (orderedCast (orderedSizeEq p.length h)).symm.continuous⟩

theorem projectAtLength_start :
    projectAtLength p h (startPoint ((p.length-3)+3)) = FramedLifts.projectFramed p (startPoint p.length) := by
  change FramedLifts.projectFramed p ((orderedCast (orderedSizeEq p.length h)).symm _) = _
  rw [←orderedCast_start (orderedSizeEq p.length h),Homeomorph.symm_apply_apply]

def orderedToFramed :
    FundamentalGroup (Ordered ((p.length-3)+3)) (startPoint ((p.length-3)+3)) →* FramedLifts.Γ p :=
  SNC.pushAt (projectAtLength p h) (projectAtLength_start p h)

def gaugeToFramed :
    FundamentalGroup (Gauge (StartF (p.length-3))) (atStartGauge (p.length-3)) →* FramedLifts.Γ p :=
  (orderedToFramed p h).comp (gaugeOrderedHom (p.length-3))

theorem framedSpherePush_kernel_gauge (y : Special.SL (Fin p.length)) (g : FramedLifts.Γ p) :
    framedSpherePush p h y g = 1 ↔ g ∈ (gaugeToFramed p h).range := by
  let n := p.length-3
  let H := orderedCast (orderedSizeEq p.length h)
  have hw : H (startPoint p.length) = startPoint (n+3) := orderedCast_start _
  rw [framedSpherePush_kernel p h y]
  constructor
  · rintro ⟨b,rfl,hb⟩
    let c : Path (startPoint (n+3)) (startPoint (n+3)) :=
      (b.map H.continuous).cast hw.symm hw.symm
    have hc (t : unitInterval) : norm (c t) = StartF n := by
      change norm (H (b t)) = norm (startPoint _)
      rw [←hw]
      exact (byLength_normalize_eq h _ _).mp (hb t)
    obtain ⟨z,hz⟩ := ordered_fibre_loop n c hc
    refine ⟨z,?_⟩
    change orderedToFramed p h (gaugeOrderedHom n z) = _
    rw [hz,orderedToFramed,SNC.pushAt_loop]
    congr 1
    apply Path.ext
    funext t
    change FramedLifts.projectFramed p (H.symm (H (b t))) = _
    rw [H.symm_apply_apply]
    rfl
  · rintro ⟨z,rfl⟩
    obtain ⟨c,rfl⟩ := PathClasses.onto z
    let b : Path (startPoint p.length) (startPoint p.length) :=
      ((c.map (gaugeAffine (StartF n)).continuous).map H.symm.continuous).cast
        (by rw [atStartGauge_affine,←hw,H.symm_apply_apply])
        (by rw [atStartGauge_affine,←hw,H.symm_apply_apply])
    refine ⟨b,?_,?_⟩
    · rw [gaugeToFramed,MonoidHom.comp_apply,gaugeOrderedHom,SNC.pushAt_loop,orderedToFramed,SNC.pushAt_loop]
      rfl
    · intro t
      apply (byLength_normalize_eq h _ _).mpr
      change norm (H (H.symm (gaugeAffine (StartF n) (c t)))) = norm (H (startPoint p.length))
      rw [hw,H.apply_symm_apply]
      exact norm_affine _

theorem framedSpherePush_same_kernel (y : Special.SL (Fin p.length)) :
    (framedSpherePush p h y).ker = (gaugeToFramed p h).range :=
  Subgroup.ext (framedSpherePush_kernel_gauge p h y)

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids
open Atlas Atlas.PathClasses Geo.Latitude
open ColoredDisk ColoredDisk.FramedLifts Geo.Rotate
open scoped Classical

def diskBySize {m k : ℕ} (e : m=k) : Disk m ≃* Disk k := by cases e; exact MulEquiv.refl _

def projectWithCast {α : Type*} (p : List α) {k : ℕ} (e : p.length=k) :
    C(Ordered k,FramedLifts.Space p) :=
  ⟨fun x => FramedLifts.projectFramed p ((orderedCast e).symm x),
    (FramedLifts.deck p).cont.comp (orderedCast e).symm.continuous⟩

theorem projectWithCast_start {α : Type*} (p : List α) {k : ℕ} (e : p.length=k) :
    projectWithCast p e (startPoint k) = FramedLifts.projectFramed p (startPoint p.length) := by
  cases e
  rfl

def uncoloured {α : Type*} (p : List α) :
    FramedLifts.Γ p →* Disk p.length :=
  (colored p).subtype.comp (FramedLifts.forget p)

theorem uncoloured_ordered {α : Type*} (p : List α) {k : ℕ} (e : p.length=k)
    (b : Path (startPoint k) (startPoint k)) :
    diskBySize e (uncoloured p
      (SNC.pushAt (projectWithCast p e) (projectWithCast_start p e) (loop b))) =
      (identification k).e (loop (b.map ((full k).cont.comp continuous_fst))) := by
  cases e
  rw [SNC.pushAt_loop]
  change (artin p (push (bare_cont p) (basepoint p) (loop _))).val = _
  rw [push_loop]
  change (identification p.length).e (erase (young p.get) (origin p.length) (loop _)) = _
  rfl

theorem gaugeToFramed_read {α : Type*} (p : List α) (h : 3≤p.length)
    (z : FundamentalGroup (Gauge (StartF (p.length-3))) (atStartGauge (p.length-3))) :
    diskBySize (orderedSizeEq p.length h) (uncoloured p (gaugeToFramed p h z)) =
      (identification ((p.length-3)+3)).e
        (SNC.pushAt (gaugePoints (StartF (p.length-3))) (atStartGauge_points (p.length-3)) z) := by
  obtain ⟨u,rfl⟩ := PathClasses.onto z
  rw [gaugeToFramed,MonoidHom.comp_apply,gaugeOrderedHom,SNC.pushAt_loop,orderedToFramed]
  change diskBySize _ (uncoloured p (SNC.pushAt (projectWithCast p (orderedSizeEq p.length h))
    (projectWithCast_start p _) (loop _))) = _
  rw [uncoloured_ordered p (orderedSizeEq p.length h)]
  rw [SNC.pushAt_loop]
  congr 1

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids
open Atlas Atlas.PathClasses Geo.Latitude RealCuts
open ColoredDisk ColoredDisk.FramedLifts Geo.Rotate
open scoped Classical

variable {α : Type*} (p : List α) (h : 3≤p.length)
local notation "N" => (p.length-3)

theorem framedSpherePush_ker_le_of_generators {G : Type} [Group G]
    (y : Special.SL (Fin p.length)) (ρ : FramedLifts.Γ p →* G)
    (stem : Path (atStartGauge N).1 (StartPole N))
    (radius : Fin (N+2) → ℝ) (pos : ∀i,0<radius i)
    (near : ∀i j,j≠i → radius i < |startMark N j-startMark N i|)
    (pole : ∀i,ρ (gaugeToFramed p h (poleFactor (atStartGauge N) stem
      (poleGen N radius pos near i))) = 1)
    (rigid : ρ (gaugeToFramed p h (loop (rigidGaugeLoop _ (atStartGauge N)))) = 1) :
    (framedSpherePush p h y).ker ≤ ρ.ker := by
  rw [framedSpherePush_same_kernel]
  rintro _ ⟨g,rfl⟩
  exact gauge_generated (atStartGauge N) stem radius pos near (ρ.comp (gaugeToFramed p h)) pole rigid g

theorem gaugeToFramed_rigid_artin :
    diskBySize (orderedSizeEq p.length h)
      (uncoloured p (gaugeToFramed p h (loop (rigidGaugeLoop _ (atStartGauge N))))) =
      (twist (N+3) 0 (N+3))⁻¹ := by
  rw [gaugeToFramed_read,SNC.pushAt_loop]
  let w := atStartGauge N
  let e := atStartGauge_points N
  let q₀ : Path (q (origin (N+3))) (gaugePoints (StartF N) w) := (Path.refl _).cast rfl e
  have H := gauge_whole_artin (StartF N) w q₀
  have E : (((rigidGaugeLoop (StartF N) w).map (gaugePoints (StartF N)).continuous).cast e.symm e.symm).Homotopic
      ((q₀.trans ((rigidGaugeLoop (StartF N) w).map (gaugePoints (StartF N)).continuous)).trans q₀.symm) := by
    generalize (rigidGaugeLoop (StartF N) w).map (gaugePoints (StartF N)).continuous = b
    have h : ((Path.refl (q (origin (N+3)))).trans (b.cast e.symm e.symm)).trans
        (Path.refl (q (origin (N+3)))) = (q₀.trans b).trans q₀.symm := by
      apply Path.ext
      rfl
    rw [←h]
    exact ⟨(Path.Homotopy.reflTrans (b.cast e.symm e.symm)).symm.trans
      (Path.Homotopy.transRefl _).symm⟩
  obtain ⟨J⟩ := E
  rw [PathClasses.hom J]
  exact H

theorem gaugeToFramed_pole_artin
    (stem : Path (atStartGauge N).1 (StartPole N))
    (radius : Fin (N+2) → ℝ) (pos : ∀i,0<radius i)
    (far : ∀i j,j≠i → 2*radius i < |startMark N j-startMark N i|) (i : Fin (N+2)) :
    ∃ g : Disk (N+3), diskBySize (orderedSizeEq p.length h)
      (uncoloured p (gaugeToFramed p h (poleFactor (atStartGauge N) stem
        (poleGen N radius pos
          (fun j k e => (show radius j < 2*radius j by linarith [pos j]).trans (far j k e)) i)))) =
      g * (twist (N+3) 0 (N+2))⁻¹ * g⁻¹ * twist (N+3) 0 (N+3) := by
  simpa only [gaugeToFramed_read] using! gaugePoleFactor_artin stem radius pos far i

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
