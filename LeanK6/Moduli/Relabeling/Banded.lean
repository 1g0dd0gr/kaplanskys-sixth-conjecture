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

public import LeanK6.Moduli.Relabeling.Lifting

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open LeanK6.Divisibility Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open scoped Classical CategoryTheory.Prod
open Moduli
variable {S T U V : Site}
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open NormalizedBoundary LeanK6.PeriodMaps.Spheres
open Gerbe

namespace Action

variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
variable (F : Action n r) (J : Join t s n a)
variable {X X' : On t r S} {Y Y' : On s r S}
variable {D : Cut n}
local notation "P" => project J r S
local notation "Q" => F.glue J S

structure Banded (D : Cut n) : Prop where
  objects : ∀ {S : Site} (W : On n r S), Fixed D W ↔ F.image J W ∈ etaleTopology S
  morphisms : ∀ {S : Site} {X X' : On t r S} {Y Y' : On s r S}
    (v : (F.glue J S).obj (X,Y) ⟶ (F.glue J S).obj (X',Y')), F.lifts J v ∈ etaleTopology S
  fibers : ∀ {S : Site} {X X' : On t r S} {Y Y' : On s r S} (u v : (X,Y) ⟶ (X',Y')),
    (F.glue J S).map u = (F.glue J S).map v ↔ ∃! z, action J X Y z ≫ u = v

theorem banded [hF : ∀ Z : Site, (F.lift Z).IsEquivalence]
    (h : F.Carries (Sew.Band.seamCut J) D) : F.Banded J D where
  objects := F.image_iff J h
  morphisms := F.locally_full J
  fibers {S X X' Y Y'} u v := by
    refine ⟨F.torsor J u v,?_⟩
    rintro ⟨z,p,_⟩
    rw [← p,CategoryTheory.Functor.map_comp,F.glue_action,Category.id_comp]

namespace Banded
variable {J} {F} (G : F.Banded J D)
include G

theorem glue_fixed (X : On t r S) (Y : On s r S) :
    Fixed D ((F.glue J S).obj (X,Y)) := by
  apply (G.objects _).mpr
  apply etaleTopology.superset_covering _ (etaleTopology.top_mem S)
  intro T f _
  exact ⟨X.restrict f,Y.restrict f,⟨𝟙 _⟩⟩

theorem fixed_iff [hF : ∀ Z : Site, (F.lift Z).IsEquivalence] (W : On n r S) :
    Fixed (Sew.Band.seamCut J) W ↔ Fixed D ((F.lift S).obj W) := by
  rw [G.objects,F.image_lift]
  exact boundary_iff J W

theorem exact_iff (u : (X,Y) ⟶ (X,Y)) :
    (Q).map u = 𝟙 _ ↔ ∃! z, action J X Y z = u := by
  have p := G.fibers (𝟙 (X,Y)) u
  simp only [CategoryTheory.Functor.map_id,Category.comp_id] at p
  exact eq_comm.trans p

open SiteCover

theorem complex_onto (x y : On t r complexPoint × On s r complexPoint) :
    Function.Surjective (fun u : x ⟶ y => (F.glue J complexPoint).map u) := by
  intro u
  obtain ⟨p,q,e⟩ := (show F.lifts J (X:=x.1) (Y:=x.2) (X':=y.1) (Y':=y.2) u (𝟙 complexPoint)
    from etale_le_pointTopology _ (G.morphisms u) _)
  exact ⟨p ×ₘ q,e⟩

end Banded
end Action

end LeanK6.Divisibility.RootAlgebra.LabelAction
end
