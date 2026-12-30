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

public import LeanK6.Rigidity.BoundaryForms.Alignment

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms
open LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.Statements.Boundary LeanK6.TraceBounds.AntipodeTrace Unpack
open DiskBraids DiskBraids.Cable Moduli BoundaryRigidity
open scoped unitInterval TensorProduct
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  (sem : Semisimple (u.T.comp D.disk))

variable (hp : 2 ≤ p.length) (g : colored p)
local notation "A" => u.T.comp D.disk
local notation "E" => system hp (u.T.comp D.disk)
local notation "a" => cls (u.pull D.disk)
local notation "F" => Slice.marking r hp g.val

omit [NeZero r] in
theorem end_loop (b : Twisted p.length r) :
    D.disk b * law.push g⁻¹ = law.push g⁻¹ * D.disk (conjDisk r g.val b) := by
  rw [map_inv,eq_inv_mul_iff_mul_eq,← mul_assoc,D.relabel g b,mul_inv_cancel_right]

omit [NeZero r] in
theorem end_flat (b : Twisted p.length r)
    (z : Dual ℂ (invSpace (Label.act (wordOf C p)))) :
    u.T (law.push g⁻¹) ((u.T.comp D.disk) (conjDisk r g.val b) z) =
    (u.T.comp D.disk) b (u.T (law.push g⁻¹) z) := by
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,← mul_apply_eq_comp,← mul_apply_eq_comp,
    ← map_mul,← map_mul,end_loop D g b]

omit [NeZero r] in
theorem end_class :
    cls (u.pull D.disk) = Canonical.mapH ((u.T.comp D.disk).comp (conjDisk r g.val))
      (u.T.comp D.disk) (u.T (law.push g⁻¹)) (end_flat D g)
      (Cochain.restrict (u.T.comp D.disk) (conjDisk r g.val) (cls (u.pull D.disk))) := by
  symm
  refine prism_linear ((u.pull D.disk).pull (conjDisk r g.val)) (u.pull D.disk)
    (u.T (law.push g⁻¹)) (end_flat D g) (u.b (law.push g⁻¹)) (fun x => ?_)
  have e := congrArg u.b (end_loop D g x)
  rw [u.cross,u.cross] at e
  change u.b (D.disk x) = u.T (law.push g⁻¹) (u.b (D.disk (conjDisk r g.val x))) +
    (u.b (law.push g⁻¹) - u.T (D.disk x) (u.b (law.push g⁻¹)))
  rw [← add_sub_assoc,add_comm (u.T _ _),← e,add_sub_cancel_right]

def endpoint : ((E).pull (rootMarking r g.val).induced).Flat E :=
  (F).identify A A _ (end_flat D g)

theorem endpoint_bijective (x : (rootAtlas p.length r).Orb) :
    Function.Bijective ((endpoint D hp g).app x) := by
  apply (F).bijective A A _ (end_flat D g) _ x
  have h (b : G) (v) : u.T b⁻¹ (u.T b v) = v := by
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one]; rfl
  exact ⟨Function.LeftInverse.injective (h _),fun v => ⟨u.T (law.push g⁻¹)⁻¹ v,by
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one]; rfl⟩⟩

theorem endpoint_class :
    (endpoint D hp g).pushH ((E).pullH (rootMarking r g.val).induced (descend hp A a)) =
      descend hp A a :=
  ((F).identify_class A A _ (end_flat D g) a).trans (congrArg (descend hp A) (end_class D g).symm)

theorem endpoint_integral {x y : (rootAtlas p.length r).Orb} (b : x ⟶ y) :
    (endpoint D hp g).app x ((periods hp A sem a).val _ _ ((rootMarking r g.val).induced.map b)) =
      (periods hp A sem a).val _ _ b :=
  ((F).identify_path A A _ (end_flat D g) sem sem a a (end_class D g) b).symm

include sem in
theorem endpoint_tangent (x : Labelled p.length r) (v : (stack r hp).K.E) :
    read hp A x (field hp A a x v) =
      u.T (law.push g⁻¹) (read hp A (g.val • x)
        (field hp A a (g.val • x) ((F).direction x v))) :=
  (F).identify_direction A A _ (end_flat D g) sem sem a a (end_class D g) x v


theorem endpoint_read (x : Labelled p.length r)
    (v : (E).fiber (rootPoint (g.val • x).proj)) :
    read hp A x ((endpoint D hp g).app (rootPoint x.proj) v) =
      u.T (law.push g⁻¹) (read hp A (g.val • x) v) := by
  have h : (F).compare x = 𝟙 (rootPoint (g.val • x).proj) := (F).compare_eq x
  refine ((F).read_identify A A _ (end_flat D g) x v).trans ?_
  have e : (E).parallel ((F).compare x) v = v := by
    rw [h]
    exact ((E).id _ _).symm.trans ((E).T_parallel (𝟙 _) v)
  rw [e]
  rfl

theorem endpoint_transport (x y : Labelled p.length r)
    (b : rootPoint x.proj ⟶ rootPoint (g.val • y).proj) (v : (E).fiber (rootPoint x.proj)) :
    read hp A y ((endpoint D hp g).app (rootPoint y.proj) ((E).parallel b v)) =
      u.T (law.push g⁻¹ * D.disk (root_paths hp x (g.val • y) b)⁻¹) (read hp A x v) := by
  rw [endpoint_read,read_parallel hp A x (g.val • y),map_mul]
  rfl

theorem endpoint_smooth {x y : Univ p.length} (γ : Path x (g.val • y))
    (v : (E).fiber (rootPoint (Labelled.param r x).proj)) :
    read hp A (Labelled.param r y)
      ((endpoint D hp g).app (rootPoint (Labelled.param r y).proj)
        ((E).parallel (smoothSegment r g.val γ) v)) =
      u.T (law.push g⁻¹) (read hp A (Labelled.param r x) v) := by
  rw [endpoint_transport D hp g (Labelled.param r x) (Labelled.param r y),
    smooth_segment_label,inv_one,map_one,mul_one]


end LeanK6.Divisibility.RootForms
end
