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

public import LeanK6.Moduli.Relabeling.Image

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

def lifts (u : (Q).obj (X,Y) ⟶ (Q).obj (X',Y')) : Sieve S where
  arrows := fun {_T} f => ∃ p : X.restrict f ⟶ X'.restrict f, ∃ q : Y.restrict f ⟶ Y'.restrict f,
    (F.glue J _T).map (p ×ₘ q) = u.restrict f
  downward_closed := by
    rintro T U f ⟨p,q,e⟩ g
    exact ⟨p.restrict g,q.restrict g,congrArg (fun a => Section.Hom.restrict a g) e⟩

theorem lift_res {U V : On n r S} (u : U ⟶ V) (f : T ⟶ S) :
    (F.lift T).map (u.restrict f) = ((F.lift S).map u).restrict f := rfl

theorem lift_member (u : (P).obj (X,Y) ⟶ (P).obj (X',Y')) (f : T ⟶ S)
    (p : X.restrict f ⟶ X'.restrict f) (q : Y.restrict f ⟶ Y'.restrict f)
    (e : (project J r T).map (p ×ₘ q) = u.restrict f) :
    (F.glue J T).map (p ×ₘ q) = ((F.lift S).map u).restrict f :=
  (congrArg (F.lift T).map e).trans (F.lift_res u f)

theorem lifts_map (u : (P).obj (X,Y) ⟶ (P).obj (X',Y')) :
    F.lifts J (X:=X) (Y:=Y) (X':=X') (Y':=Y') ((F.lift S).map u) ∈ etaleTopology S := by
  apply etaleTopology.superset_covering _ (Gerbe.locally_full J u)
  rintro T f ⟨p,q,e⟩
  exact ⟨p,q,F.lift_member J u f p q e⟩

variable [hF : ∀ Z : Site, (F.lift Z).IsEquivalence]

theorem locally_full (v : (Q).obj (X,Y) ⟶ (Q).obj (X',Y')) :
    F.lifts J v ∈ etaleTopology S := by
  let u := (F.lift S).preimage (X:=(P).obj (X,Y)) (Y:=(P).obj (X',Y')) v
  have h : (F.lift S).map u = v := (F.lift S).map_preimage _
  exact (congrArg (F.lifts J (X:=X) (Y:=Y) (X':=X') (Y':=Y')) h) ▸ F.lifts_map J u

theorem map_iff (u v : (X,Y) ⟶ (X',Y')) :
    (Q).map u = (Q).map v ↔ (P).map u = (P).map v :=
  ⟨fun e => (F.lift S).map_injective e,congrArg (F.lift S).map⟩

theorem torsor (u v : (X,Y) ⟶ (X',Y')) (e : (Q).map u = (Q).map v) :
    ∃! z, action J X Y z ≫ u = v :=
  Gerbe.torsor J u v ((F.map_iff J u v).mp e)

omit hF in
theorem glue_action (X : On t r S) (Y : On s r S) (z : rootsOfUnity r S.unop) :
    (F.glue J S).map (action J X Y z) = 𝟙 _ := by
  exact (congrArg (F.lift S).map (project_action J X Y z)).trans ((F.lift S).map_id _)

end Action

end LeanK6.Divisibility.RootAlgebra.LabelAction
end
