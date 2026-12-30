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

public import LeanK6.TensorNorms.Filtrations.Tag
public import LeanK6.Divisibility.TensorProducts.Turn

public section

/-! # The two coevaluations in the final bend of §7.2 -/

noncomputable section
namespace LeanK6.TraceBounds.Stage
open LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.GroundField LeanK6.Ultra
open scoped Kronecker

attribute [local implicit_reducible] Tag.prod Tag.unit Letter.tensor Letter.empty
  LeanK6.Flag.TensorSlots.State.contra

set_option maxHeartbeats 600000
set_option maxRecDepth 5000

variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra (Local p) H] {b : Basis ι (Local p) H} {hb : Fits b t}
  (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
  {M : Forgotten b hb} (R : M.Ribbon hs)
local notation "K" => Local p
local infixr:63 " ⊙ " => Tag.prod

namespace Tag

@[expose, implicit_reducible] def contra (P : Tag b hb) : Tag b hb := ⟨_,P.form.dual hs⟩

@[expose, implicit_reducible] def bent (P Q : Tag b hb) : Tag b hb :=
  (P.contra hs ⊙ P) ⊙ (Q ⊙ Q.contra hs)

end Tag

namespace Bound

theorem zeroTensor {A B C D : Tag b hb}
    {F : Matrix B.V A.V K} {G : Matrix D.V C.V K}
    (hF : Bound M A B F 0) (hG : Bound M C D G 0) :
    Bound M (A ⊙ C) (B ⊙ D) (F ⊗ₖ G) 0 := by
  obtain ⟨hF,eF⟩ := hF
  obtain ⟨hG,eG⟩ := hG
  refine ⟨arrows.tensor (read_valid b hb) hF hG,?_⟩
  have h := (M.tensor A.form B.form C.form D.form ⟨F,hF⟩ ⟨G,hG⟩).symm
  exact ((zero_add (0 : WithTop ℝ)).symm.trans_le (add_le_add eF eG)).trans_eq h

include R in
theorem id0 (A : Tag b hb) : Bound M A A 1 0 := R.ident A.form

include R in
theorem assoc0 (A B C : Tag b hb) :
    Bound M ((A ⊙ B) ⊙ C) (A ⊙ (B ⊙ C)) (perm K (Equiv.prodAssoc A.V B.V C.V)) 0 :=
  (R.assoc A.form B.form C.form).1

include R in
theorem unassoc0 (A B C : Tag b hb) :
    Bound M (A ⊙ (B ⊙ C)) ((A ⊙ B) ⊙ C) (perm K (Equiv.prodAssoc A.V B.V C.V).symm) 0 :=
  (R.assoc A.form B.form C.form).2

include R in
theorem leftIntro0 (A : Tag b hb) :
    Bound M A (Tag.unit b hb ⊙ A) (perm K (Equiv.punitProd A.V).symm) 0 :=
  (R.lunit A.form).2

include R in
theorem rightIntro0 (A : Tag b hb) :
    Bound M A (A ⊙ Tag.unit b hb) (perm K (Equiv.prodPUnit A.V).symm) 0 :=
  (R.runit A.form).2

include R in
theorem rightExit0 (A : Tag b hb) :
    Bound M (A ⊙ Tag.unit b hb) A (perm K (Equiv.prodPUnit A.V)) 0 :=
  (R.runit A.form).1

end Bound
namespace Bend

theorem perm_prod_right {A B C : Type} [DecidableEq B] [DecidableEq C] (e : A ≃ B) :
    perm K e ⊗ₖ (1 : Matrix C C K) = perm K (e.prodCongr (Equiv.refl C)) := by
  ext ⟨a,c⟩ ⟨a',c'⟩
  simp only [Matrix.kronecker_apply,perm,Matrix.of_apply,Equiv.prodCongr_apply,
    Matrix.one_apply]
  split <;> split <;> simp_all

theorem perm_prod_left {A B C : Type} [DecidableEq A] [DecidableEq C] (e : B ≃ C) :
    (1 : Matrix A A K) ⊗ₖ perm K e = perm K ((Equiv.refl A).prodCongr e) := by
  ext ⟨a,c⟩ ⟨a',c'⟩
  simp only [Matrix.kronecker_apply,perm,Matrix.of_apply,Equiv.prodCongr_apply,
    Matrix.one_apply]
  split <;> split <;> simp_all

variable {P A Q : Tag b hb}

include R in
theorem left (F : Matrix Unit (((P.contra hs ⊙ P) ⊙ A).V) K)
    (hF : Bound M ((P.contra hs ⊙ P) ⊙ A) (Tag.unit b hb) F 0) :
    Bound M (P ⊙ A) P (Matrix.of fun r c => F () ((r,c.1),c.2)) 0 := by
  let D := P.contra hs
  let I := Tag.unit b hb
  have hc : Bound M I (P ⊙ D) (Duality.cup K P.V) 0 := R.cupLeft P.form
  have he : Bound M (I ⊙ (P ⊙ A)) ((P ⊙ D) ⊙ (P ⊙ A))
      (Duality.cup K P.V ⊗ₖ (1 : Matrix (P ⊙ A).V (P ⊙ A).V K)) 0 :=
    Bound.zeroTensor hc (Bound.id0 hs R (P ⊙ A))
  have hx := Bound.before he (Bound.leftIntro0 hs R (P ⊙ A))
  have h₁ := Bound.after (Bound.unassoc0 hs R (P ⊙ D) P A) hx
  have h₃ := Bound.after (Bound.zeroTensor (Bound.assoc0 hs R P D P) (Bound.id0 hs R A)) h₁
  have h₄ := Bound.after (Bound.assoc0 hs R P (D ⊙ P) A) h₃
  have h₅ := Bound.after (Bound.zeroTensor (Bound.id0 hs R P) hF) h₄
  have h₆ := Bound.after (Bound.rightExit0 hs R P) h₅
  convert h₆ using 1
  ext r c
  simp only [perm_prod_right,perm_mul_entry,Matrix.of_apply]
  rw [Matrix.mul_apply]
  simp only [perm_mul_entry,mul_perm_entry,Duality.cup,Duality.cap]
  change F () ((r,c.1),c.2) =
    ∑ z : P.V × ((P.V × P.V) × A.V),
      ((1 : Matrix P.V P.V K) r z.1 * F () z.2) *
      ((1 : Matrix P.V P.V K) z.1 z.2.1.1 *
        (1 : Matrix (P.V × A.V) (P.V × A.V) K) (z.2.1.2,z.2.2) c)
  rcases c with ⟨c,d⟩
  simp [Matrix.one_apply,Fintype.sum_prod_type,Prod.mk.injEq, ite_mul, mul_ite, ite_and]

include R in
theorem right (F : Matrix P.V ((P ⊙ (Q ⊙ Q.contra hs)).V) K)
    (hF : Bound M (P ⊙ (Q ⊙ Q.contra hs)) P F 0) :
    Bound M (P ⊙ Q) (P ⊙ Q) (Matrix.of fun r c => F r.1 (c.1,(c.2,r.2))) 0 := by
  let D := Q.contra hs
  let I := Tag.unit b hb
  have hc : Bound M I (D ⊙ Q) (Duality.cup K Q.V) 0 := R.cup Q.form
  have he : Bound M ((P ⊙ Q) ⊙ I) ((P ⊙ Q) ⊙ (D ⊙ Q))
      ((1 : Matrix (P ⊙ Q).V (P ⊙ Q).V K) ⊗ₖ Duality.cup K Q.V) 0 :=
    Bound.zeroTensor (Bound.id0 hs R (P ⊙ Q)) hc
  have hx := Bound.before he (Bound.rightIntro0 hs R (P ⊙ Q))
  have h₁ := Bound.after (Bound.assoc0 hs R P Q (D ⊙ Q)) hx
  have h₂ := Bound.after (Bound.zeroTensor (Bound.id0 hs R P)
    (Bound.unassoc0 hs R Q D Q)) h₁
  have h₃ := Bound.after (Bound.unassoc0 hs R P (Q ⊙ D) Q) h₂
  have h₄ := Bound.after (Bound.zeroTensor hF (Bound.id0 hs R Q)) h₃
  convert h₄ using 1
  ext r c
  simp only [perm_prod_left,Matrix.of_apply]
  rw [Matrix.mul_apply]
  simp only [perm_mul_entry,mul_perm_entry,Duality.cup,Duality.cap]
  change F r.1 (c.1,(c.2,r.2)) =
    ∑ z : (P.V × (Q.V × Q.V)) × Q.V,
      (F r.1 z.1 * (1 : Matrix Q.V Q.V K) r.2 z.2) *
      ((1 : Matrix (P.V × Q.V) (P.V × Q.V) K) (z.1.1,z.1.2.1) c *
        (1 : Matrix Q.V Q.V K) z.1.2.2 z.2)
  rcases c with ⟨c,d⟩
  simp [Matrix.one_apply,Fintype.sum_prod_type,Prod.mk.injEq, mul_ite, ite_and]

include R in
theorem all (P Q : Tag b hb) (F : Matrix Unit (P.bent hs Q).V K)
    (hF : Bound M (P.bent hs Q) (Tag.unit b hb) F 0) :
    Bound M (P ⊙ Q) (P ⊙ Q) (Matrix.of fun r c => F () ((r.1,c.1),(c.2,r.2))) 0 := by
  exact right hs R _ (left hs R F hF)

end Bend
end LeanK6.TraceBounds.Stage
