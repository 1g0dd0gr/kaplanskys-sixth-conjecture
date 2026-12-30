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

public import LeanK6.Algebra.ScalarExtension.Regular
public import LeanK6.Algebra.ScalarExtension.EndomorphismScalars
public import LeanK6.TensorNorms.SimpleObjects.Dual

/-! # No new simples after extending scalars -/
@[expose] public section
noncomputable section
namespace LeanK6.ChangeField
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Simple LeanK6.Structure
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {k E ι S J : Type} [Field k] [Field E] [Algebra k E] [Fintype ι] [Fintype S] [Fintype J]
    {t : Table ι} {x : Slot ι → k} {y : Slot ι → E}
    {L : S → Letter.{0} t x} {R : J → Letter.{0} t y}

theorem reindex (B : Family R) (e : S ≃ J) : Family (fun a => R (e a)) where
  pos a := B.pos _
  schur a := B.schur _
  off a c hac := B.off _ _ (e.injective.ne hac)
  split Y := by
    obtain ⟨Q⟩ := B.split Y
    refine ⟨⟨fun a => Q.n (e a),fun a => Q.u (e a),fun a => Q.p (e a),
      fun a => Q.hu (e a),fun a => Q.hp (e a),fun a => Q.dual (e a),?_⟩⟩
    exact (e.sum_comp (fun j => ∑ i, Q.u j i * Q.p j i)).trans Q.complete

theorem total_of_hits (h : algebraMap k E ∘ x = y) (A : Family L) (B : Family R)
    (hR : ∀ j, ∃ a, ∃ f : Matrix (R j).V (L a).V E,
      f ∈ Maps (send (algebraMap k E) h (L a)) (R j) ∧ f ≠ 0) :
    Family (fun a => send (algebraMap k E) h (L a)) := by
  let L' := fun a => send (algebraMap k E) h (L a)
  have hex (a : S) : ∃ j, Nonempty (Iso (R j) (L' a)) := by
    haveI : Nonempty (L' a).V := A.pos a
    exact (Classical.choice (B.split (L' a))).isomorphic B (send_schur h A a)
  choose i hi using hex
  let q := fun a => Classical.choice (hi a)
  have inj : Function.Injective i := by
    intro a c he
    have hq : Nonempty (Iso (L' a) (L' c)) := by
      have ha : Iso (R (i c)) (L' a) := he ▸ q a
      exact ⟨ha.symm.trans (q c)⟩
    obtain ⟨e⟩ := hq
    by_contra hne
    obtain ⟨r⟩ := A.pos a
    have hz := send_off h A a c hne e.f e.hf
    have hg := e.gf
    rw [hz,Matrix.mul_zero] at hg
    apply zero_ne_one (α := E)
    simpa only [Matrix.zero_apply,Matrix.one_apply_eq] using congrArg (fun M => M r r) hg
  have surj : Function.Surjective i := by
    intro j
    obtain ⟨a,f,hf,hne⟩ := hR j
    refine ⟨a,?_⟩
    by_contra hn
    have hz := B.off _ _ hn _ (Maps.comp hf (q a).hf)
    apply hne
    have hh := congrArg (· * (q a).g) hz
    rwa [Matrix.mul_assoc,(q a).fg,Matrix.mul_one,Matrix.zero_mul] at hh
  exact (reindex B (Equiv.ofBijective i ⟨inj,surj⟩)).move q

theorem complete [DecidableEq ι] [IsAlgClosed E] [CharZero E]
    {H J : Type} [Ring H] [HopfAlgebra k H] {b : Basis ι k H} (hb : Fits b t)
    [Ring J] [HopfAlgebra E J] {c : Basis ι E J} (hc : Fits c t)
    (hs : Function.Involutive (HopfAlgebra.antipode E (A := J)))
    (h : algebraMap k E ∘ read b = read c)
    {L : S → Letter.{0} t (read b)} (A : Family L) :
    Family (fun a => send (algebraMap k E) h (L a)) := by
  obtain ⟨_,R,_,B,_⟩ := central_simples c hc hs
  refine total_of_hits h A B fun j => ?_
  exact hits hb h A (R j) (Classical.choice (B.pos j))

end LeanK6.ChangeField
