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

public import LeanK6.Moduli.Relabeling.Rotation
public import LeanK6.Moduli.Relabeling.LiftEquivalence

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

variable (σ : Equiv.Perm (Fin m))

omit [Fact (2 ≤ m)] [NeZero r] in
theorem frame_heq {R : Type} [CommRing R] [Algebra ℂ R] {A B : Tree m}
    {x : Frame A r R} {y : Frame B r R} (ht : A = B) (hb : HEq x.base y.base)
    (hc : x.coeff = y.coeff) (hs : x.sectionVal = y.sectionVal) : HEq x y := by
  subst B
  exact heq_of_eq (Frame.ext (eq_of_heq hb) hc hs)

omit [NeZero r] in
theorem reframe_symm {R : Type} [CommRing R] [Algebra ℂ R] {A : Tree m}
    (x : Frame A r R) : HEq (reframe σ.symm (reframe σ x)) x := by
  refine frame_heq (tree_symm σ A) (coarse_symm σ x.base) ?_ ?_
  · funext k
    change (weight σ.symm (coarse σ x.base) (idx σ k))⁻¹ *
      (reframe σ x).coeff (idx σ k) = _
    rw [reframe_coeff,← mul_assoc,← mul_inv_rev,weight_symm,inv_one,one_mul]
  · funext k
    exact reframe_section σ x k

omit [NeZero r] in
theorem move_symm (x : Framed m r S) : move σ.symm (move σ x) = x := by
  exact (Framed.mk.injEq _ _ _ _).mpr ⟨tree_symm σ _,reframe_symm σ x.value⟩

def move_comp (r : ℕ) [NeZero r] (S : Site) :
    moveFunctor σ r S ⋙ moveFunctor σ.symm r S ≅ 𝟭 (Framed m r S) :=
  NatIso.ofComponents (fun x => eqToIso (move_symm σ x)) (fun {x y} u => by
    refine Framed.hom_ext (x := move σ.symm (move σ x)) (y := y) ?_
    intro k
    simp only [eqToIso.hom, Framed.scale_comp, Framed.scale_eqToHom, mul_one, one_mul]
    change Framed.scale u (idx σ.symm (idx σ k)) = Framed.scale u k
    rw [idx_symm])

def frameEquivalence (r : ℕ) [NeZero r] (S : Site) : Framed m r S ≌ Framed m r S :=
  CategoryTheory.Equivalence.mk (moveFunctor σ r S) (moveFunctor σ.symm r S)
    (move_comp σ r S).symm (move_comp σ.symm r S)

instance relabel_equivalence (r : ℕ) [NeZero r] (S : Site) :
    ((relabel σ r).lift S).IsEquivalence :=
  (relabel σ r).lift_equivalence (fun Z => (frameEquivalence σ r Z).isEquivalence_functor) S

end LeanK6.Divisibility.RootAlgebra.LabelAction
end
