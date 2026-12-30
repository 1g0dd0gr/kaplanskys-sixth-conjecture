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

public import LeanK6.Moduli.RootStacks.Rotations.TurnPaths

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Turning
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter
open Refinement

variable {m r : ℕ} {T U : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]
variable {M N : Type} [CommGroup M] [CommGroup N]

open CategoryTheory Orbifold Presentations

namespace Transport
variable {A B D : Type} [Groupoid.{0} A] [Groupoid.{0} B] [Groupoid.{0} D]
    {P : Resolution A B} {U : A ⥤ D} {F : B ⥤ D}
    (L : ResolutionMap.Lift P U) (t : P.proj ⋙ F ≅ U)

def coordinate (y : B) : F.obj y ≅ L.obj y :=
  eqToIso (congrArg F.obj (P.over y).symm) ≪≫ t.app (P.choose y) ≪≫ eqToIso (L.equality y)

def present : B ⥤ D where
  obj := L.obj
  map {x y} f := (coordinate L t x).inv ≫ F.map f ≫ (coordinate L t y).hom
  map_id x := by rw [F.map_id,Category.id_comp,Iso.inv_hom_id]
  map_comp f g := by
    simp only [F.map_comp,Category.assoc,Iso.hom_inv_id_assoc]

def comparison : F ≅ present L t :=
  NatIso.ofComponents (coordinate L t) (by
    intro x y f
    change _ = (coordinate L t x).hom ≫
      ((coordinate L t x).inv ≫ F.map f ≫ (coordinate L t y).hom)
    rw [Iso.hom_inv_id_assoc])

theorem coordinate_on (x : A) :
    (coordinate L t (P.proj.obj x)).hom = t.hom.app x ≫ eqToHom (L.exact_obj x) := by
  have w := t.hom.naturality (P.liftIdentity x)
  rw [CategoryTheory.Functor.comp_map,P.proj_identity,L.map_lift,eqToHom_map] at w
  have v := congrArg (fun f =>
    eqToHom (congrArg F.obj (P.over (P.proj.obj x)).symm) ≫ f ≫ eqToHom (L.exact_obj x)) w
  simp only [Category.assoc,eqToHom_trans_assoc,eqToHom_refl,Category.id_comp,
    eqToHom_trans] at v
  exact v.symm

theorem strict : U = P.proj ⋙ present L t := by
  refine CategoryTheory.Functor.ext_of_iso
    (t.symm ≪≫ CategoryTheory.Functor.isoWhiskerLeft P.proj (comparison L t)) L.exact_obj ?_
  intro x
  change t.inv.app x ≫ (coordinate L t (P.proj.obj x)).hom = eqToHom (L.exact_obj x)
  rw [coordinate_on,Iso.inv_hom_id_app_assoc]

end Transport

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
