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

public import LeanK6.Moduli.RootStacks.BoundaryGerbes.GerbeEpi

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 62000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical CategoryTheory.Prod
variable {S T U V : Site}
open Algebraic RootAlgebra Clutching
open LeanK6.PeriodMaps.Spheres
namespace Gerbe
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open Framed

variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)] (J : Join t s n a)
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)
variable {X X' : On t r S} {Y Y' : On s r S}
local notation "F" => rule J r
local notation "P" => project J r S


def OnDivisor (W : On n r S) : Prop := ∀ {T : Site} (f : T ⟶ S) (h : W.domain f),
  (frame (W.obj f h)).value.sectionVal (Sew.Band.node J) = 0

theorem vanishing (X : On t r S) (Y : On s r S) : OnDivisor J ((P).obj (X,Y)) := by
  intro T f h
  let z := (F).selected X Y f h
  exact (Sew.Band.divisor_invariant J z.iso).mpr (Sew.Band.in_divisor J _ _)

variable {W W' : On n r S}

theorem zero_change (f : T ⟶ S) (h : W.domain f) (g : U ⟶ T) :
    g.unop.hom ((frame (W.obj f h)).value.sectionVal (Sew.Band.node J)) = 0 ↔
      (frame (W.obj (g ≫ f) (W.domain.downward_closed h g))).value.sectionVal (Sew.Band.node J) = 0 :=
  Sew.Band.divisor_invariant J (reset (W.obj f h) g ≫ frameHom _ _ (W.change f h g))

theorem closed (P' : Sieve S) (hp : P' ∈ etaleTopology S)
    (e : ∀ {T : Site} (f : T ⟶ S) (h : W.domain f), P' f →
      (frame (W.obj f h)).value.sectionVal (Sew.Band.node J) = 0) :
    OnDivisor J W := by
  intro T f h
  refine Frame.Transport.unique_scalar (etaleTopology.pullback_stable f hp) _ _ (fun g hg => ?_)
  rw [map_zero]
  exact (zero_change J f h g).mpr (e (g ≫ f) _ hg)

theorem stable (u : W ⟶ W') (e : OnDivisor J W) : OnDivisor J W' :=
  closed J W.domain W.cover fun f h' h =>
    (Sew.Band.divisor_invariant J (frameHom _ _ (u.app f h h'))).mp (e f h)

theorem from_cover (P' : Sieve S) (hp : P' ∈ etaleTopology S)
    (e : ∀ {T : Site} (f : T ⟶ S), P' f → OnDivisor J (W.restrict f)) :
    OnDivisor J W :=
  closed J P' hp fun f h k => e f k (𝟙 _) h

def essential (W : On n r S) : Sieve S where
  arrows := fun {_T} f => ∃ (X : On t r _T) (Y : On s r _T),
    Nonempty ((project J r _T).obj (X,Y) ⟶ W.restrict f)
  downward_closed := by
    rintro T U f ⟨x,y,⟨u⟩⟩ g
    exact ⟨x.restrict g,y.restrict g,⟨u.restrict g⟩⟩

theorem essential_at (f : T ⟶ S) (h : W.domain f) (x : Local t r T) (y : Local s r T)
    (e : assemble J x y ⟶ frame (W.obj f h)) : essential J W f := by
  let X := Section.single (A:=roots t r) x
  let Y := Section.single (A:=roots s r) y
  let L := (F).output X Y
  have a : L.domain (𝟙 T) :=
    ⟨Sieve.top_apply _,Sieve.top_apply _,⟨⟨W.obj f h,inv e⟩⟩⟩
  let b := (F).selected X Y (𝟙 T) a
  let u : L.obj (𝟙 T) a ⟶ W.obj f h := (frameHom _ _).symm (b.iso ≫ e)
  exact ⟨X,Y,⟨extend (X:=L) (Y:=W.restrict f) (𝟙 T) a h u⟩⟩


def productFrame (x : Framed t r S) (y : Framed s r S) : Framed n r S :=
  ⟨_,Sew.glue J x.value y.value⟩

def productMap {x x' : Framed t r S} {y y' : Framed s r S} (u : x ⟶ x') (v : y ⟶ y') :
    productFrame J x y ⟶ productFrame J x' y' := Sew.map J u v

omit [NeZero r] in
theorem product_pull (x : Framed t r S) (y : Framed s r S) (f : T ⟶ S) :
    (productFrame J x y).pull f = productFrame J (x.pull f) (y.pull f) :=
  congrArg (Framed.mk _) (Sew.glue_push J f.unop.hom.toRingHom x.value y.value)

theorem essential_iff (W : On n r S) :
    essential J W ∈ etaleTopology S ↔ OnDivisor J W := by
  constructor
  · intro h
    refine from_cover J _ h ?_
    rintro T f ⟨x,y,⟨a⟩⟩
    exact stable J a (vanishing J x y)
  · intro e
    apply etaleTopology.transitive W.cover
    intro T f h
    obtain ⟨C,D,p,q,⟨u⟩⟩ := Sew.Band.comes_from J (frame (W.obj f h)).value (e f h)
    let x : Framed t r T := ⟨C,p⟩
    let y : Framed s r T := ⟨D,q⟩
    let a : productFrame J x y ⟶ frame (W.obj f h) := u
    refine etaleTopology.superset_covering ?_ (etaleTopology.intersection_covering
      (Frame.covering (Z:=T) p) (Frame.covering (Z:=T) q))
    rintro U g ⟨hx,hy⟩
    obtain ⟨b⟩ := normalizes x g hx
    obtain ⟨c⟩ := normalizes y g hy
    let j := productMap J b.iso c.iso
    let k := eqToHom (product_pull J x y g).symm
    let t := res g a
    let l := reset (W.obj f h) g
    let r' := frameHom _ _ (W.change f h g)
    let d := j ≫ k ≫ t ≫ l ≫ r'
    exact essential_at J (g ≫ f) (W.domain.downward_closed h g) b.obj c.obj d

end Gerbe

end LeanK6.Divisibility.RootComparison.Etale
end
