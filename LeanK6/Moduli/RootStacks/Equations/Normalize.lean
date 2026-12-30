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

public import LeanK6.Moduli.RootStacks.Equations.Normalizer
public import LeanK6.Moduli.Stacks.StacksOverSchemes.Site
public import Mathlib.RingTheory.Ideal.GoingUp

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
variable {m r : ℕ} {T : Tree m}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

namespace Frame

open CategoryTheory Algebraic.Fibered

theorem above (f : R →ₐ[ℂ] S) (hf : Function.Injective f) (fin : f.toRingHom.Finite)
    (p : Ideal R) (hp : p.IsPrime) :
    ∃ q : Ideal S, q.IsPrime ∧ q.comap f.toRingHom = p := by
  let := f.toRingHom.toAlgebra
  have : Module.Finite R S := fin
  have h : (⊥ : Ideal S).under R ≤ p := by
    change RingHom.ker f.toRingHom ≤ p
    intro x hx
    have e : x = 0 := hf (Eq.trans (show f x = 0 from hx) (map_zero f).symm)
    rw [e]; exact p.zero_mem
  obtain ⟨q,_,hq,e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p ⊥ h
  exact ⟨q,hq,e⟩

variable {Z : Site} [Fact (2 ≤ m)] [NeZero r]

def sieve (x : Frame T r Z.unop) : Sieve Z where
  arrows := fun {Y} f => ∃ i : TreeIndex m, ∃ y : Slice (tree i) r Y.unop,
    Nonempty (Transport y.frame (x.push f.unop.hom.toRingHom))
  downward_closed := by
    rintro Y W f ⟨i,y,⟨a⟩⟩ g
    exact ⟨i,y.push g.unop.hom.toRingHom,
      ⟨(Transport.push g.unop.hom a).cast (y.frame_push g.unop.hom.toRingHom).symm rfl⟩⟩

theorem covering (x : Frame T r Z.unop) : sieve x ∈ etaleTopology Z := by
  apply covers_etale
  intro p hp
  obtain ⟨B,_,_,f,hi,hf,he,y,a⟩ := x.exists_normalizer
  obtain ⟨q,hq,w⟩ := above f hi hf p hp
  exact ⟨Opposite.op (CommAlgCat.of ℂ B),(CommAlgCat.ofHom f).op,⟨index T,y,a⟩,he,q,hq,w⟩

end Frame

end LeanK6.Divisibility.RootAlgebra
end
