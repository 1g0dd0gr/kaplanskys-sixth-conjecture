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

public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra.Normalization
theorem unique_over_component {A B S : Type} [CommRing A] [CommRing B] [CommRing S]
    (J : Ideal A) (u : A →+* B) (p : B →+* (A ⧸ J))
    (h : ∀ a, p (u a) = Ideal.Quotient.mk J a) (f : A →+* S) :
    (∃! g : B →+* S, g.comp u = f ∧ RingHom.ker p ≤ RingHom.ker g) ↔
      J ≤ RingHom.ker f := by
  constructor
  · rintro ⟨g,⟨rfl,hg⟩,_⟩ a ha
    apply hg
    rw [RingHom.mem_ker,h,Ideal.Quotient.eq_zero_iff_mem]
    exact ha
  intro hf
  let l := Ideal.Quotient.lift J f (fun _ ha => hf ha)
  refine ⟨l.comp p,⟨RingHom.ext (fun a => ?_),?_⟩,?_⟩
  · change l (p (u a)) = f a
    rw [h]
    rfl
  · intro b hb
    change p b = 0 at hb
    change l (p b) = 0
    rw [hb,map_zero]
  · rintro g ⟨hu,hg⟩
    apply RingHom.ext
    intro b
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (p b)
    have hz : g (b - u a) = 0 := hg (show p (b - u a) = 0 by rw [map_sub,h,ha,sub_self])
    rw [map_sub,sub_eq_zero] at hz
    change g b = l (p b)
    rw [hz,← ha]
    exact DFunLike.congr_fun hu a

end LeanK6.Divisibility.RootAlgebra.Normalization
end
