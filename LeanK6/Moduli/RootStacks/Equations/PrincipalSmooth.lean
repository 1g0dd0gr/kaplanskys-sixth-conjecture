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

public import LeanK6.Moduli.RootStacks.Equations.Principal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical

namespace Principal
open PolynomialData
variable {I : Type} [Fintype I] (p : MvPolynomial I ℂ)

abbrev rows (x : (space p).C) : Equations (space p) x where
  K := Unit
  row := id
  den := 1
  nonzero := by simp [PolynomialData.value]
  coeff _ _ := 1
  factor j := by
    rw [Fintype.sum_unique]

theorem jac_rename (x v : Option I → ℂ) :
    jac (rename some p) x v = jac p (x ∘ some) (v ∘ some) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [rename_C,jac_C,jac_C]
  | add p q hp hq => rw [map_add,jac_add,jac_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,rename_X,jac_mul,jac_mul,hp,jac_X,jac_X]
    simp only [PolynomialData.value,aeval_X,aeval_rename,Function.comp_apply]

theorem row_eq (x : (space p).C) (v : Option I → ℂ) (j : Unit) :
    (rows p x).jacobian v j =
      aeval (read p x) p * v none + x.val none * jac p (read p x) (v ∘ some) := by
  change jac (rename some p * X none - 1) x.val v = _
  rw [sub_eq_add_neg,← map_one (C : ℂ →+* MvPolynomial (Option I) ℂ),
    ← map_neg,jac_add,jac_C,add_zero,jac_mul,jac_rename,jac_X]
  simp only [PolynomialData.value,aeval_X,aeval_rename,read]

theorem smooth (n : ℕ) (card : Fintype.card I = n) : Smooth (space p) n := by
  intro x
  let e : Fin n ≃ I := (Fintype.equivFinOfCardEq card).symm
  refine ⟨rows p x,some ∘ e,?_,?_⟩
  · intro v w h
    have a : v ∘ some = w ∘ some := by
      funext i
      obtain ⟨j,rfl⟩ := e.surjective i
      exact congrFun (congrArg Prod.fst h) j
    have c := congrFun (congrArg Prod.snd h) ()
    change (rows p x).jacobian v () = (rows p x).jacobian w () at c
    rw [row_eq,row_eq,a] at c
    funext i
    rcases i with _|i
    · exact (unit p x).mul_right_injective (add_right_cancel c)
    · exact congrFun a i
  · rintro ⟨z,y⟩
    let a : I → ℂ := z ∘ e.symm
    let t := (y () - x.val none * jac p (read p x) a) / aeval (read p x) p
    let v : Option I → ℂ := fun i => i.elim t a
    refine ⟨v,Prod.ext (funext fun i => ?_) (funext fun j => ?_)⟩
    · exact congrArg z (e.symm_apply_apply i)
    · change (rows p x).jacobian v j = y j
      rw [row_eq]
      change aeval (read p x) p * t + x.val none * jac p (read p x) a = _
      unfold t
      rw [mul_div_cancel₀ _ (eval_nonzero p x),sub_add_cancel]

end Principal

end LeanK6.Divisibility.RootAlgebra
end
