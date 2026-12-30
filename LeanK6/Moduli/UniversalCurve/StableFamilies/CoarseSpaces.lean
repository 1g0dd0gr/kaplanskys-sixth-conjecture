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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.Represent
public import LeanK6.Moduli.UniversalCurve.LocalCharts.Adapted
public import LeanK6.Moduli.RootStacks.Equations.ChartRing
public import LeanK6.Moduli.RootStacks.Ratios.Ordinary

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


open Universal

variable {m : ℕ} (T U : Tree m)

abbrev baseAt := spec (Slice.Ring T 1)

def raw : Data m (baseAt T).unop :=
  Data.coordinates (Slice.universal T 1).base

theorem fits : (raw T).Fits T := Data.fits _

def entry (f : X ⟶ baseAt T) : CrossRatios m X :=
  global ((raw T).push f.unop.hom.toRingHom)

theorem entry_natural (f : X ⟶ baseAt T) (g : Y ⟶ X) :
    pull g (entry T f) = entry T (g ≫ f) := rfl

theorem raw_push (f : X ⟶ baseAt T) :
    (raw T).push f.unop.hom.toRingHom =
      Data.coordinates ((Slice.universal T 1).push f.unop.hom.toRingHom).base := by
  rw [raw,Data.coordinates_push,Slice.base_push]

theorem recover_slice {R : Type} [CommRing R] (u : Slice T 1 R) :
    Ordinary.slice u.base = u := by
  refine Slice.ext rfl ?_
  exact funext fun _ => pow_one _

theorem entry_injective : Function.Injective (entry (X:=X) T) := by
  intro f g e
  rw [entry,entry,global_iff,raw_push,raw_push] at e
  apply Quiver.Hom.unop_inj
  apply CommAlgCat.hom_ext
  apply Slice.coord_ext
  have l := congrArg Ordinary.slice (Data.eq_of_rel e)
  rw [recover_slice,recover_slice] at l
  exact l

def parameter (d : Data m X.unop) (h : d.Fits T) : X ⟶ baseAt T :=
  (CommAlgCat.ofHom (Ordinary.slice h.chart).eval).op

theorem realizes (d : Data m X.unop) (h : d.Fits T) :
    entry T (parameter T d h) = global d := by
  rw [entry,global_iff,raw_push]
  change (Data.coordinates ((Slice.universal T 1).push (Ordinary.slice h.chart).eval.toRingHom).base).Rel d
  rw [Slice.universal_eval,Ordinary.base]
  exact h.represents

theorem entry_iff (d : Data m X.unop) :
    (∃ f : X ⟶ baseAt T, global d = entry T f) ↔ d.Fits T := by
  refine ⟨?_,fun h => ⟨parameter T d h,(realizes T d h).symm⟩⟩
  rintro ⟨f,e⟩
  exact ((fits T).push f.unop.hom.toRingHom).transfer ((global_iff.mp e).symm)

theorem overlap (f : X ⟶ baseAt T) :
    IsUnit (f.unop.hom ((raw T).minor U)) ↔ ∃ g : X ⟶ baseAt U, entry T f = entry U g := by
  change IsUnit (f.unop.hom.toRingHom ((raw T).minor U)) ↔ _
  rw [← Data.minor_push (raw T) U f.unop.hom.toRingHom,Data.minor_unit]
  exact (entry_iff U _).symm

def coarse (m : ℕ) : Atlas (presheaf m) where
  I := TreeIndex m
  U i := baseAt (tree i)
  point i := entry (tree i)
  natural i := entry_natural (tree i)
  injective i := entry_injective (tree i)
  key i j := (raw (tree i)).minor (tree j)
  overlap i j := overlap (tree i) (tree j)

theorem coarse_cover (hm : 2 ≤ m) : (coarse m).Covers := by
  intro X x
  obtain ⟨u,rfl⟩ := Quotient.exists_rep (show CrossRatios m X from x)
  refine etaleTopology.superset_covering ?_ (Windows.adapted_cover hm u)
  rintro Y f ⟨h,i,k⟩
  exact ⟨i,parameter (tree i) (u.data f h) k,(u.local_value f h).trans (realizes _ _ k).symm⟩

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
