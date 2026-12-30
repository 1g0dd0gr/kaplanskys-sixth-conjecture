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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocIso
public import LeanK6.Moduli.RootStacks.BoundaryGerbes.GerbeDivisor

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical CategoryTheory.Prod
open Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open RootComparison.Etale.Clutching.Framed RootComparison.Etale.Gerbe
open LeanK6.PeriodMaps.Spheres
variable {S T U V : Site}
variable {m t s n a r : ℕ} [NeZero r]
variable {ι : Type} {d : ι → ℕ} [∀ i, Fact (2 ≤ d i)] {P Q : Plan d n}

def tile (P : Plan d n) (x : ∀ i, Framed (d i) r S) : Framed n r S :=
  ⟨_,P.frame (fun i => (x i).value)⟩

variable [Fact (2 ≤ n)] {x y z : ∀ i, Framed (d i) r S} {v : ∀ i, Framed (d i) r T}

def tileMap (P : Plan d n) (u : ∀ i, x i ⟶ y i) : P.tile x ⟶ P.tile y :=
  P.arrow u

omit [NeZero r] in
theorem tile_scale (P : Plan d n) (u : ∀ i, x i ⟶ y i) :
    Framed.scale (P.tileMap u) = P.slots fun i => Framed.scale (u i) :=
  P.arrow_scale u

omit [NeZero r] in
theorem tile_join (P : Plan d n) (u : ∀ i, x i ⟶ y i) (w : ∀ i, y i ⟶ z i) :
    P.tileMap (fun i => u i ≫ w i) = P.tileMap u ≫ P.tileMap w :=
  P.arrow_join u w

omit [Fact (2 ≤ n)] [NeZero r] [∀ i, Fact (2 ≤ d i)] in
theorem tile_pull (P : Plan d n) (x : ∀ i, Framed (d i) r S) (f : T ⟶ S) :
    (P.tile x).pull f = P.tile (fun i => (x i).pull f) :=
  congrArg (Framed.mk _) (P.frame_push (fun i => (x i).value) f.unop.hom.toRingHom)

def tileVia (P : Plan d n) (f : T ⟶ S) (u : ∀ i, (x i).pull f ⟶ v i) :
    (P.tile x).pull f ⟶ P.tile v :=
  eqToHom (P.tile_pull x f) ≫ P.tileMap u

omit [NeZero r] in
theorem tileVia_scale (P : Plan d n) (f : T ⟶ S) (u : ∀ i, (x i).pull f ⟶ v i) :
    Framed.scale (P.tileVia f u) = P.slots fun i => Framed.scale (u i) := by
  funext k
  simp only [tileVia, scale_comp, scale_eqToHom, one_mul, tile_scale]

namespace Same
variable [Finite ι]

def bridge (e : P.Same Q) (x : ∀ i, Framed (d i) r S) : P.tile x ⟶ Q.tile x :=
  e.iso (fun i => (x i).value)

theorem bridge_natural (e : P.Same Q) (u : ∀ i, x i ⟶ y i) :
    P.tileMap u ≫ e.bridge y = e.bridge x ≫ Q.tileMap u :=
  e.natural u

theorem bridge_base (e : P.Same Q) (x : ∀ i, Framed (d i) r S) (f : T ⟶ S) :
    res f (e.bridge x) ≫ eqToHom (Q.tile_pull x f) =
      eqToHom (P.tile_pull x f) ≫ e.bridge (fun i => (x i).pull f) := by
  refine Framed.hom_ext fun k => ?_
  simp only [scale_comp,scale_eqToHom,mul_one,one_mul]
  have p := e.iso_push (fun i => (x i).value) f.unop.hom
  exact (Frame.Transport.scale_cast _ _ _ k).symm.trans
    (congrArg (fun h => Frame.Transport.scale h k) p)

theorem bridge_via (e : P.Same Q) (f : T ⟶ S) (u : ∀ i, (x i).pull f ⟶ v i) :
    res f (e.bridge x) ≫ Q.tileVia f u = P.tileVia f u ≫ e.bridge v := by
  rw [tileVia,tileVia,← Category.assoc,e.bridge_base,Category.assoc,Category.assoc,e.bridge_natural]

end Same

end LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
end
