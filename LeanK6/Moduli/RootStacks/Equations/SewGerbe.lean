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

public import LeanK6.Moduli.RootStacks.Equations.SewCover

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset
namespace Sew
variable {m t s n a r : ℕ}
variable {C C' : Tree t} {D D' : Tree s} {G : Tree n} {J : Join t s n a}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

open Grafted
variable {G' : Tree n} {T T' : Tree m}


namespace Band
variable (J : Join t s n a)


variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)

open LeanK6.Divisibility.RootAlgebra.Frame

variable {x : Frame C r R} {y : Frame D r R} {x' : Frame C' r R} {y' : Frame D' r R}
    (u : Transport (glue J x y) (glue J x' y'))


def turn (p : Fiber J u) (ζ : rootsOfUnity r R) : Fiber J u where
  val := ((kernel J x y ζ).val.1.join p.val.1,(kernel J x y ζ).val.2.join p.val.2)
  property := by rw [map_join,(kernel J x y ζ).property,p.property,Transport.id_join]

theorem turn_eq (p : Fiber J u) (ζ : rootsOfUnity r R) :
    turn J u p ζ = sheet J u (select J u p) ζ := by
  apply (splitFiber J u).injective
  change select J u _ = select J u (fill J u (deck J u (select J u p) ζ))
  rw [select_fill]
  apply Subtype.ext
  change (kernel J x y ζ).val.1.scale (left J) * p.val.1.scale (left J) =
    ζ.val * p.val.1.scale (left J)
  rw [kernel_left,ite_eq_left rfl]

theorem torsor (p q : Fiber J u) : ∃! ζ : rootsOfUnity r R, turn J u p ζ = q := by
  let e := sheet J u (select J u p)
  refine ⟨e.symm q,(turn_eq J u p _).trans (e.apply_symm_apply q),?_⟩
  intro ζ h
  exact e.injective (((turn_eq J u p ζ).symm.trans h).trans (e.apply_symm_apply q).symm)

theorem divisor_invariant {z : Frame G r R} {z' : Frame G' r R} (a : Transport z z') :
    z.sectionVal (node J) = 0 ↔ z'.sectionVal (node J) = 0 := by
  rw [← a.sections]
  exact ⟨fun h => (a.scale _).isUnit.mul_right_inj.mp (h.trans (mul_zero _).symm),
    fun h => by rw [h,mul_zero]⟩

open Algebraic.Fibered CategoryTheory
variable {Z : Site} [NeZero r]
variable {x : Frame C r Z.unop} {y : Frame D r Z.unop}
    {x' : Frame C' r Z.unop} {y' : Frame D' r Z.unop}
    (u : Transport (glue J x y) (glue J x' y'))

def sieve : Sieve Z where
  arrows := fun {_Y} f => Nonempty (Fiber J (pull J u f.unop.hom))
  downward_closed := by
    rintro Y W f ⟨p⟩ g
    let q := pushFiber J (pull J u f.unop.hom) g.unop.hom p
    exact ⟨⟨q.val,q.property.trans (pull_comp J u f.unop.hom g.unop.hom)⟩⟩

theorem covering : sieve J u ∈ etaleTopology Z := by
  apply covers_etale
  intro p hp
  obtain ⟨A,_,_,f,hi,hf,he,w⟩ := locally_lift J u
  obtain ⟨q,hq,e⟩ := Frame.above f hi hf p hp
  exact ⟨Opposite.op (CommAlgCat.of ℂ A),(CommAlgCat.ofHom f).op,w,he,q,hq,e⟩

end Band

end Sew

end LeanK6.Divisibility.RootAlgebra
end
