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

public import LeanK6.TensorNorms.TensorTrees.Frame
public import LeanK6.TensorNorms.SimpleObjects.Dual

/-! # Roots and dual trees -/
@[expose] public section
noncomputable section
namespace LeanK6.Tree
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Simple LeanK6.Flag.TensorSlots
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local implicit_reducible] State.contra Copies.singleton Copies.flip
set_option maxHeartbeats 200000

variable {S K ι : Type} [Field K] [Fintype ι] {t : Table ι} {x : Slot ι → K}
    [Fintype S] [DecidableEq S]

namespace Copies
theorem sum_root {M : Type} [AddCommMonoid M] (a : S)
    (f : ∀ c, (singleton a).I c → M) : ∑ c, ∑ i, f c i = f a ⟨rfl⟩ := by
  rw [Fintype.sum_eq_single a]
  · letI : Unique ((singleton a).I a) := ⟨⟨⟨rfl⟩⟩,fun i => by cases i; rfl⟩
    exact Fintype.sum_unique (f a)
  · intro c h
    exact Finset.sum_eq_zero fun i _ => (h i.down).elim

end Copies
namespace Frame
variable {L : S → Letter.{0} t x} {X : Letter.{0} t x}

def same {a : S} (q : Iso (L a) X) (c : S) (h : (Copies.singleton a).I c) : Iso (L c) X :=
  h.down.symm ▸ q

def root (a : S) (q : Iso (L a) X) : Frame (Copies.singleton a) L X where
  u c i := (same q c i).f
  p c i := (same q c i).g
  hu c i := (same q c i).hf
  hp c i := (same q c i).hg
  dual c i j := by
    have he : i = j := by cases i; cases j; rfl
    rw [ite_eq_left he,he,(same q c j).gf]
  complete := by
    rw [Copies.sum_root]
    exact q.fg

def scaled (X : Letter.{0} t x) (s : Kˣ) : Iso X X where
  f := (↑(s⁻¹) : K) • 1
  g := (s : K) • 1
  hf := (Maps _ _).smul_mem _ (Maps.ident X)
  hg := (Maps _ _).smul_mem _ (Maps.ident X)
  fg := by rw [Matrix.smul_mul,Matrix.one_mul,smul_smul,Units.inv_mul,one_smul]
  gf := by rw [Matrix.smul_mul,Matrix.one_mul,smul_smul,Units.mul_inv,one_smul]

section
variable {H : Type} [Ring H] [HopfAlgebra K H] [DecidableEq ι]
    {b : Basis ι K H} {hb : Fits b t}
    {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
    {L : S → Letter.{0} t (read b)} {X : Letter.{0} t (read b)} {A : Copies S}
    (star : S → S) (hstar : Function.Involutive star)
    (h : Legal b hb hs) (q : ∀ a, Iso (L (star a)) (Simple.dual b hb hs (L a)))
    (P : Frame A L X)

def flipped (hstar : Function.Involutive star) (h : Legal b hb hs)
    (q : ∀ a, Iso (L (star a)) (Simple.dual b hb hs (L a))) (P : Frame A L X) :
    Frame (A.flip star) L (Simple.dual b hb hs X) where
  u a i := (P.p (star a) i)ᵀ * (q a).fᵀ
  p a i := (q a).gᵀ * (P.u (star a) i)ᵀ
  hu a i := Maps.comp (V := Simple.dual b hb hs (L (star a))) (transpose_maps b hb hs (P.hp (star a) i)) (h.transpose_iso (q a)).hf
  hp a i := Maps.comp (V := Simple.dual b hb hs (L (star a))) (h.transpose_iso (q a)).hg (transpose_maps b hb hs (P.hu (star a) i))
  dual a i j := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (P.u _ i)ᵀ,← Matrix.transpose_mul,P.dual]
    by_cases he : i = j
    · subst i
      simp only [ite_true,Matrix.transpose_one,Matrix.one_mul]
      exact (h.transpose_iso (q a)).gf
    · simp only [Ne.symm he,he,ite_false,Matrix.transpose_zero,Matrix.zero_mul,Matrix.mul_zero]
  complete := by
    have he := congrArg Matrix.transpose P.complete
    rw [Matrix.transpose_one,Matrix.transpose_sum] at he
    let e : S ≃ S := ⟨star,star,hstar,hstar⟩
    refine Eq.trans ?_ he
    conv_rhs => rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (q a).fᵀ,← Matrix.transpose_mul,
      (q a).gf,Matrix.transpose_one,Matrix.one_mul,Matrix.transpose_mul]
    rfl

end
end Frame
end LeanK6.Tree
