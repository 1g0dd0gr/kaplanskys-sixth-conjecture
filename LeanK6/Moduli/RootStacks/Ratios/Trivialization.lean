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

public import LeanK6.Moduli.RootStacks.Ratios.Canonical
public import LeanK6.Moduli.RootStacks.Ratios.Slopes

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 60000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}


namespace Line
variable [Fact (2 ≤ m)]

def chartBase (x : Local m 1 S) : Discrete (CrossRatios m S) := .mk (global (entries x))

def chartBaseIso (x : Local m 1 S) :
    chartBase x ≅ (forget m 1 S).obj (Section.single (A:=roots m 1) x) :=
  eqToIso (congrArg Discrete.mk (underlying_single x).symm)

abbrev model (x : Local m 1 S) : Bundle m S :=
  (bundle m 1 S).obj (Section.single x)

def trivialization (x : Local m 1 S) : (canonical m S).obj (chartBase x) ≅ model x :=
  (canonical m S).mapIso (chartBaseIso x) ≪≫ (canonicalIso m S).app (Section.single x)

theorem model_coord (x : Local m 1 S) (f : T ⟶ S) (k : Index m) :
    coord ((model x).obj f trivial) k = f.unop.hom ((read x).base.sectionAt k) := by
  refine (bundle_coord (Section.single (A:=roots m 1) x) f trivial k).trans ?_
  rw [Ordinary.sectionVal]
  exact Slice.section_push f.unop.hom.toRingHom (read x) k

theorem model_trivial (x : Local m 1 S) (f : T ⟶ S) (g : U ⟶ T) (k : Index m) :
    scale ((model x).change f trivial g) k = 1 := rfl

variable {x y : Local m 1 S}

def baseHom (p : x ⟶ y) : chartBase x ⟶ chartBase y :=
  eqToHom (congrArg Discrete.mk ((global_iff (S:=S)).mpr (entries_change p)))

def change (p : x ⟶ y) : model x ⟶ model y :=
  (trivialization x).inv ≫ (canonical m S).map (baseHom p) ≫ (trivialization y).hom

theorem change_eq (p : x ⟶ y) :
    change p = (bundle m 1 S).map (Section.basicMap (A:=roots m 1) p) := by
  let u := Section.basicMap (A:=roots m 1) p
  apply (cancel_epi (trivialization x).hom).mp
  rw [change,Iso.hom_inv_id_assoc]
  change (canonical m S).map (baseHom p) ≫ (canonical m S).map (chartBaseIso y).hom ≫
      (canonicalIso m S).hom.app (Section.single y) =
    ((canonical m S).map (chartBaseIso x).hom ≫
      (canonicalIso m S).hom.app (Section.single x)) ≫ (bundle m 1 S).map u
  have e : baseHom p ≫ (chartBaseIso y).hom =
      (chartBaseIso x).hom ≫ (forget m 1 S).map u := Subsingleton.elim _ _
  rw [← Category.assoc,← CategoryTheory.Functor.map_comp,e,CategoryTheory.Functor.map_comp,
    Category.assoc,Category.assoc]
  exact congrArg ((canonical m S).map (chartBaseIso x).hom ≫ ·)
    ((canonicalIso m S).hom.naturality u)

theorem change_scale (p : x ⟶ y) (k : Index m) :
    scalar (change p) (𝟙 S) trivial trivial k = localScale p k := by
  rw [change_eq]
  exact bundle_scalar (Section.basicMap (A:=roots m 1) p) _ _ _ _

theorem change_weight (p : x ⟶ y) (k : Index m) :
    scalar (change p) (𝟙 S) trivial trivial k =
      (Data.common_iff.mpr (entries_change p)).weight Fact.out k :=
  (change_scale p k).trans (linear (x:=read x) (y:=read y) p rfl rfl _ k)

end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
