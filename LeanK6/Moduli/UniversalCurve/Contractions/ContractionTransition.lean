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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionFork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered

namespace Contraction

variable {R S : Type} [CommRing R] [CommRing S] {m : ℕ}
variable {D E : Distance m} {d e : Data m R} {T : Tree m}
namespace FromData

def transition (b c k : R) : Form R := ⟨0,b,c-k,-c⟩

theorem transition_primitive {b c k : R} (e : b = 1 ∨ c = 1 ∨ k = 1) :
    (transition b c k).Primitive := by
  rcases e with e|e|e
  · exact ⟨0,1,0,0,by simp only [transition,e]; ring⟩
  · exact ⟨0,0,0,-1,by simp only [transition,e]; ring⟩
  exact ⟨0,0,-1,-1,by simp only [transition,e]; ring⟩

theorem transition_eval {l : Fin m} {b c k : R} (h : D.a ≠ l)
    (hb : d.Reads D.a D.b l b) (hc : d.Reads D.a E.a l c)
    (hk : d.Reads D.a E.b l k) (p : Data.Moving d) :
    (transition b c k).eval (coordinate p D) (coordinate p E) = 0 := by
  have e := Data.Moving.eliminate (p.coprime h)
    ((p.change h D.ne (Data.Reads.zero d _ _) hb).symm.trans (mul_comm _ _))
    (p.change h E.ne hc hk)
  dsimp only [Form.eval,coordinate,Components.coordinate,transition]
  linear_combination e

theorem linked (D E : Distance m) (p : Data.Moving d) (h : d.Fits T) :
    (axis d D).Linked (axis d E) (coordinate p D) (coordinate p E) := by
  obtain ⟨l,g,e,ib,ic,ik⟩ := four T D E
  have hb := Data.reads (h _ _ g _ ib)
  have hc := Data.reads (h _ _ g _ ic)
  have hk := Data.reads (h _ _ g _ ik)
  refine ⟨_,transition_primitive ?_,
    fun i => transition_eval g hb hc hk (Data.Moving.marked d i),transition_eval g hb hc hk p⟩
  rcases e with rfl|rfl|rfl
  · exact .inl (Data.Reads.one d g).read_eq
  · exact .inr (.inl (Data.Reads.one d g).read_eq)
  exact .inr (.inr (Data.Reads.one d g).read_eq)

theorem localLink {X : Site} {d : Data m X.unop} (D E : Distance m) (p : Data.Moving d) :
    (axis d D).LocalLink (axis d E) (coordinate p D) (coordinate p E) := by
  intro a b e
  apply Frame.Transport.unique_scalar (Data.covering (S:=X) d)
  rintro Y f ⟨T,hT⟩
  refine e f.unop.hom.toRingHom ?_
  rw [axis_push,axis_push]
  exact linked D E (p.push f.unop.hom.toRingHom) hT

end FromData

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
