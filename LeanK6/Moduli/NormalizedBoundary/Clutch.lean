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

public import LeanK6.Moduli.NormalizedBoundary.Fixed
public import LeanK6.Moduli.RootStacks.BoundaryGerbes.GerbeDivisor
public import LeanK6.Moduli.Stacks.StacksOverSchemes.SiteCoverIff

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 115000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical
variable {r : ℕ} [NeZero r]
variable {S T U V : Site}

open LeanK6.PeriodMaps.Spheres SiteCover

variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)] (J : Join t s n a)

def sew (X : Ambient t r S) (Y : Ambient s r S) : Object n r S :=
  ⟨(Gerbe.project J r S).obj (X,Y),Components.oneAt S.unop (Sew.Band.seamCut J),
    (Equations.oneAt_iff _ _).mpr (Gerbe.vanishing J X Y)⟩

def clutch (r : ℕ) [NeZero r] (S : Site) : Ambient t r S × Ambient s r S ⥤ Object n r S where
  obj Z := sew J Z.1 Z.2
  map u := ⟨(Gerbe.project J r S).map u,rfl⟩
  map_id Z := Object.Hom.ext ((Gerbe.project J r S).map_id Z)
  map_comp u v := Object.Hom.ext ((Gerbe.project J r S).map_comp u v)

theorem sew_components (X : Ambient t r S) (Y : Ambient s r S) :
    (sew J X Y).components = Components.oneAt S.unop (Sew.Band.seamCut J) := rfl

theorem sew_fixed (X : Ambient t r S) (Y : Ambient s r S) :
    Fixed (Sew.Band.seamCut J) ((Gerbe.project J r S).obj (X,Y)) :=
  ⟨sew J X Y,rfl,rfl⟩

def image (W : Object n r S) : Sieve S where
  arrows := fun {T} f => ∃ (X : Ambient t r T) (Y : Ambient s r T),
    Nonempty (sew J X Y ⟶ W.restrict f)
  downward_closed := by
    rintro T U f ⟨X,Y,⟨u⟩⟩ g
    refine ⟨X.restrict g,Y.restrict g,⟨⟨u.map.restrict g,?_⟩⟩⟩
    exact (Components.pull_oneAt (Sew.Band.seamCut J) g).symm.trans
      (congrArg (·.pull g) u.agree)

theorem image_iff (W : Object n r S) (f : T ⟶ S) :
    image J W f ↔ Gerbe.essential J W.obj f ∧
      (W.restrict f).components = Components.oneAt T.unop (Sew.Band.seamCut J) := by
  constructor
  · rintro ⟨X,Y,⟨u⟩⟩
    exact ⟨⟨X,Y,⟨u.map⟩⟩,u.agree.symm⟩
  rintro ⟨⟨X,Y,⟨u⟩⟩,h⟩
  exact ⟨X,Y,⟨⟨u,h.symm⟩⟩⟩

theorem image_eq (W : Object n r S)
    (h : W.components = Components.oneAt S.unop (Sew.Band.seamCut J)) :
    image J W = Gerbe.essential J W.obj := by
  apply le_antisymm
  · exact fun _ f p => ((image_iff J W f).mp p).1
  intro T f p
  exact (image_iff J W f).mpr ⟨p,(congrArg (·.pull f) h).trans (Components.pull_oneAt _ f)⟩

theorem image_cover (W : Object n r S) :
    image J W ∈ etaleTopology S ↔
      W.components = Components.oneAt S.unop (Sew.Band.seamCut J) := by
  constructor
  · intro h
    exact Components.unique h _ _ fun f hf =>
      ((image_iff J W f).mp hf).2.trans (Components.pull_oneAt _ f).symm
  intro h
  rw [image_eq J W h,Gerbe.essential_iff]
  exact (Equations.oneAt_iff _ W.obj).mp (h ▸ W.equation)

theorem point_component (W : Object n r complexPoint) :
    W.index = Sew.Band.seamCut J ↔
      ∃ (X : Ambient t r complexPoint) (Y : Ambient s r complexPoint),
        Nonempty (sew J X Y ⟶ W) := by
  constructor
  · intro h
    exact show image J W (𝟙 complexPoint) from etale_le_pointTopology _
      ((image_cover J W).mpr ((W.index_iff _).mp h)) _
  rintro ⟨X,Y,⟨u⟩⟩
  exact (Object.no_exchange u).symm.trans (((sew J X Y).index_iff _).mpr rfl)

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
