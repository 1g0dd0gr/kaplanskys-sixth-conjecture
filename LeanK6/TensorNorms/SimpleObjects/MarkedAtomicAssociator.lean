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
public import LeanK6.TensorNorms.SimpleObjects.MarkedClosureUnit
/-!
Restricting the word associator to three simple letters gives its
matrix of coefficients in the chosen bases.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Tree.WordRoute
open LeanK6.Rigidity LeanK6.Structure LeanK6.Exhaust Matrix
attribute [local implicit_reducible] copies Copies.product Copies.singleton
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S K : Type} [Fintype S] [DecidableEq S] [Field K] (D : Shape S) (F : Rules S)

def atomicLeft (a b c e : S) : F.Left a b c e ≃ WordIx D F (((W.atom a).tensor (.atom b)).tensor (.atom c)) e where
  toFun z := ⟨z.1,c,⟨a,b,⟨rfl⟩,⟨rfl⟩,z.2.1⟩,⟨rfl⟩,z.2.2⟩
  invFun := by
    rintro ⟨p,c',⟨a',b',⟨ha⟩,⟨hb⟩,r⟩,⟨hc⟩,s⟩
    subst a'; subst b'; subst c'
    exact ⟨p,r,s⟩
  left_inv := by rintro ⟨p,r,s⟩; rfl
  right_inv := by
    rintro ⟨p,c',⟨a',b',⟨ha⟩,⟨hb⟩,r⟩,⟨hc⟩,s⟩
    subst a'; subst b'; subst c'; rfl

def atomicRight (a b c e : S) : F.Right a b c e ≃ WordIx D F ((W.atom a).tensor ((W.atom b).tensor (.atom c))) e where
  toFun z := ⟨a,z.1,⟨rfl⟩,⟨b,c,⟨rfl⟩,⟨rfl⟩,z.2.1⟩,z.2.2⟩
  invFun := by
    rintro ⟨a',q,⟨ha⟩,⟨b',c',⟨hb⟩,⟨hc⟩,r⟩,s⟩
    subst a'; subst b'; subst c'
    exact ⟨q,r,s⟩
  left_inv := by rintro ⟨q,r,s⟩; rfl
  right_inv := by
    rintro ⟨a',q,⟨ha⟩,⟨b',c',⟨hb⟩,⟨hc⟩,r⟩,s⟩
    subst a'; subst b'; subst c'; rfl

theorem atomic_forward (a b c e : S) (y : D.Entry F → K) :
    ((forward D F (.atom a) (.atom b) (.atom c)).coeff y e).submatrix
      (atomicRight D F a b c e) (atomicLeft D F a b c e) = (D.assoc F y).m a b c e := by
  ext j i
  change (∑ l : F.Right a b c e, if atomicRight D F a b c e l = atomicRight D F a b c e j
    then (D.assoc F y).m a b c e l i else 0) = _
  simp only [(atomicRight D F a b c e).injective.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem atomic_backward (a b c e : S) (y : D.Entry F → K) :
    ((backward D F (.atom a) (.atom b) (.atom c)).coeff y e).submatrix
      (atomicLeft D F a b c e) (atomicRight D F a b c e) = (D.assoc F y).inv a b c e := by
  ext i j
  change (∑ l : F.Right a b c e, if atomicRight D F a b c e l = atomicRight D F a b c e j
    then (D.assoc F y).inv a b c e i l else 0) = _
  simp only [(atomicRight D F a b c e).injective.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
end LeanK6.Tree.WordRoute

namespace LeanK6.Simple.Data
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Exhaust LeanK6.Rigidity LeanK6.Structure LeanK6.Tree LeanK6.Tree.WordRoute
open LeanK6.IntegralTensors.Orbit LeanK6.Closure
variable {K H ι S : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} {hb : Fits b t}
    {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
    [Fintype S] [DecidableEq S] (T : Data b hb hs S) [CharZero K]

theorem closure_native_assoc_inverse (y : T.shape.Entry T.rules → K)
    (hy : OnClosure T.rules.n T.shape.src T.shape.tgt T.tuple y) :
    T.rules.LeftInverse (T.shape.assoc T.rules y) ∧ ∀ a b c e,
       (T.shape.assoc T.rules y).m a b c e * (T.shape.assoc T.rules y).inv a b c e = 1 := by
  have each (a b c e : S) := T.closure_assoc_inverses (.atom a) (.atom b) (.atom c) y hy e
  constructor <;> intro a b c e
  · rw [← atomic_backward,← atomic_forward,submatrix_mul_equiv]
    have h := congrArg (fun M => M.submatrix (atomicLeft T.shape T.rules a b c e) (atomicLeft T.shape T.rules a b c e))
      (each a b c e).1
    exact h.trans (submatrix_one_equiv _)
  · rw [← atomic_forward,← atomic_backward,submatrix_mul_equiv]
    have h := congrArg (fun M => M.submatrix (atomicRight T.shape T.rules a b c e) (atomicRight T.shape T.rules a b c e))
      (each a b c e).2
    exact h.trans (submatrix_one_equiv _)
end LeanK6.Simple.Data
