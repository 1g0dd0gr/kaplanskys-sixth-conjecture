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

public import LeanK6.Rigidity.Cohomology.Sphere.ArcPower
public import LeanK6.Rigidity.Cohomology.Extension.SheafEdge
public import LeanK6.ColoredSpheres.RibbonOperators.Torsion

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.GroundField
open Atlas Atlas.PathClasses Geo.Latitude Geo.Petal RealCuts
open ColoredDisk ColoredDisk.FramedLifts
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 6600
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5800

open SNC
section
variable {M:Type} [Fintype M] [DecidableEq M]
  {F X:Type*} [TopologicalSpace F] [TopologicalSpace X] (z:F) (i:M)

def pin : C(Hole,Poly M true × F):=
  ⟨fun t => (fun j => if j=i then t else SNC.half,z),
   (continuous_pi fun j => by by_cases a:j=i <;> simp only [a,↓reduceIte] <;> first | exact continuous_id | exact continuous_const).prodMk continuous_const⟩

theorem pin_half : pin z i SNC.half = (SNC.middle M,z) := by
  apply Prod.ext
  · funext j
    change (if j=i then SNC.half else SNC.half)=SNC.half
    simp
  · rfl

theorem pin_circle (t:unitInterval):
    pin z i (circle SNC.half t) = tangentMeridian M z i t:= by
  apply Prod.ext
  · funext j
    change (if j=i then circle SNC.half t else SNC.half) = sideLoop (SNC.middle M) i j t
    by_cases hj:j=i <;> simp only [sideLoop,hj,↓reduceIte]
    rfl
  · rfl

theorem move_base {o a b:X} (s:Path o a) (q:Path a a) (u:Path b b)
    (ha:b=a) (eq:∀t,u t=q t) :
    PointCollisions.around s q=PointCollisions.around (s.cast rfl ha) u:=by
  subst b
  have e : u=q:=Path.ext (funext eq)
  subst u
  rfl

end
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.GroundField
open Atlas Atlas.PathClasses Geo.Latitude Geo.Petal RealCuts
open ColoredDisk ColoredDisk.FramedLifts
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 6600
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5800

open SNC
section
variable {V W G:Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [Group G]

theorem finite_piece (R:G→*(V ≃ₗ[ℂ] V)) (S:G→*(W≃ₗ[ℂ]W))
    (t:W→ₗ[ℂ]V) (inj:Function.Injective t) (eq:∀g x,t (S g x)=R g (t x))
    (g:G) (o:IsOfFinOrder (R g)) : IsOfFinOrder (S g):=by
  obtain ⟨n,hn,hit⟩:=isOfFinOrder_iff_pow_eq_one.mp o
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨n,hn,?_⟩
  rw [←map_pow]
  apply LinearEquiv.ext
  intro x
  apply inj
  rw [eq,map_pow,hit]
  rfl
end

variable {α:Type*} {Y:Type*} [TopologicalSpace Y]

def Transverse (p:List α) (h:3≤p.length) {m:ℕ} {j:C(SphereSpace p h,Y)} (A:Boundary j m):Prop:=
  ∀y,letI : Nonempty (Fin (A.count y)):=Fin.pos_iff_nonempty.mp (A.pos y)
     ∀i:Fin (A.count y), ArcInput p h ((A.patch y).part.comp (pin 0 i))

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
