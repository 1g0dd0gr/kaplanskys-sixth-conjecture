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

public import LeanK6.Moduli.RootStacks.Rotations.TurnEvaluation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 840000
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


open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootComparison.Etale RootComparison.Etale.Clutching
open RootComparison.Etale.Clutching.Framed
open scoped Pseudofunctor.StrongTrans

variable {S T U V : Site} {r : ℕ} [NeZero r]
local notation "h₃" => (by decide : 2 ≤ 3)
local instance : Fact (2 ≤ 3) := ⟨h₃⟩

open RootComparison RootComparison.Etale.Bundled SiteCover
open scoped CategoryTheory.Prod

variable {X Y Z : (Bundle.objects 3 r).Pt S.unop}

abbrev attached (X Y Z : (Bundle.objects 3 r).Pt S.unop) :=
  (lift (S:=S) Z).Hom ((rule r).output (lift X) (lift Y))

abbrev overlap (X Y Z : (Bundle.objects 3 r).Pt S.unop) : Sieve S :=
  Domain Z ⊓ (rule r).domain (lift X) (lift Y)

theorem overlap_cover : overlap (S:=S) X Y Z ∈ etaleTopology S :=
  etaleTopology.intersection_covering (lift (S:=S) Z).cover
    ((rule r).covers (lift X) (lift Y))

def multiplier (p : attached (S:=S) X Y Z) (k : Index 3) (f : T ⟶ S)
    (h : overlap X Y Z f) : T.unopˣ :=
  Framed.scale ((rule r).frameArrow p f h.1 h.2) k

theorem collar_unit (f : T ⟶ S) (hx : Domain X f) (hy : Domain Y f)
    (g : U ⟶ T) (k : Index 3) :
    Framed.scale ((rule r).change (lift X) (lift Y) f hx hy g) k = 1 := by
  rw [Rule.change,Rule.via,Framed.scale_comp,Framed.scale_eqToHom,one_mul]
  exact change_scale X f hx g (pick k)

theorem multiplier_res (p : attached (S:=S) X Y Z) (k : Index 3) (f : T ⟶ S)
    (h : overlap X Y Z f) (g : U ⟶ T) :
    Units.map g.unop.hom.toMonoidHom (multiplier p k f h) =
      multiplier p k (g ≫ f) ((overlap X Y Z).downward_closed h g) := by
  have e := congrArg (fun a => Framed.scale a k) ((rule r).frameArrow_res p f h.1 h.2 g)
  simp only [Framed.scale_comp,Framed.scale_push,reset,Framed.scale_eqToHom,one_mul] at e
  erw [collar_unit (X:=X) (Y:=Y),change_scale Z,mul_one,one_mul] at e
  exact e

theorem multiplier_descends (p : attached (S:=S) X Y Z) (k : Index 3) :
    ∃ w : S.unopˣ, ∀ {T : Site} (f : T ⟶ S) (h : overlap X Y Z f),
      Units.map f.unop.hom.toMonoidHom w = multiplier p k f h :=
  Frame.Transport.glue_unit overlap_cover (multiplier p k) (multiplier_res p k)

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
