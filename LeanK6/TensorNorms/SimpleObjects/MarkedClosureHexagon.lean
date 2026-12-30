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
public import LeanK6.TensorNorms.FusionNorms.Hexagon

@[expose] public section
noncomputable section

namespace LeanK6.Tree.WordRoute

open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Simple LeanK6.Exhaust LeanK6.Rigidity LeanK6.Structure LeanK6.Closure
open scoped Kronecker

variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
  {t : Table ι} {r : Slot ι → K}

section Physical

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem physical_hex_right (h : Valid t r) (D : Coaction r A) (P : Action t K B) (Q : Action t K C) :
    perm K (Equiv.prodAssoc B C A) *
      (cross D (P.tensor h Q) * perm K (Equiv.prodAssoc A B C)) =
    ((1 : Matrix B B K) ⊗ₖ cross D Q) *
      (perm K (Equiv.prodAssoc B A C) * (cross D P ⊗ₖ (1 : Matrix C C K))) := by
  ext ⟨b,c,a⟩ ⟨⟨a',b'⟩,c'⟩
  rw [perm_mul_entry, mul_perm_entry]
  refine (Fus.Tail.cross_tensor_target h D P Q b c a a' b' c').trans ?_
  rw [Matrix.mul_apply]
  simp [perm_mul_entry, Matrix.one_apply, Fintype.sum_prod_type, ite_mul, mul_ite]

theorem physical_hex_left (h : Valid t r) (D : Coaction r A) (E : Coaction r B) (P : Action t K C) :
    perm K (Equiv.prodAssoc C A B).symm *
      (cross (D.tensor h E) P * perm K (Equiv.prodAssoc A B C).symm) =
    (cross D P ⊗ₖ (1 : Matrix B B K)) *
      (perm K (Equiv.prodAssoc A C B).symm * ((1 : Matrix A A K) ⊗ₖ cross E P)) := by
  ext ⟨⟨c,a⟩,b⟩ ⟨a',b',c'⟩
  rw [perm_mul_entry, mul_perm_entry]
  refine (Fus.Tail.cross_tensor_source h D E P c a b a' b' c').trans ?_
  rw [Matrix.mul_apply]
  simp [perm_mul_entry, Matrix.one_apply, Fintype.sum_prod_type, ite_mul, mul_ite]

end Physical

section Inverse

variable {S : Type} [Fintype S] [DecidableEq S] (D : Shape S) (F : Rules S)

attribute [local implicit_reducible] copies Copies.product
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def unbraidCoeff (u v : W S) (x : D.Entry F → K) (e : S)
    (j : WordIx D F (u.tensor v) e) (i : WordIx D F (v.tensor u) e) : K :=
  let ⟨b,a,ib,ia,l⟩ := i
  emit (fun r : Fin (F.n (a,b,e)) => (⟨a,b,ia,ib,r⟩ : WordIx D F (u.tensor v) e))
    (fun r => D.uncrossing F x a b e r l) j

def unbraid (u v : W S) : WordRoute (K := K) D F (v.tensor u) (u.tensor v) where
  coeff x e := Matrix.of (unbraidCoeff D F u v x e)
  regular e j i := by
    rcases i with ⟨b,a,ib,ia,r⟩
    exact emit_reg _ (fun x l => D.uncrossing F x a b e l r) (fun _ => reg_entry _) j

theorem emit_inverse {I J X Y : Type} [Fintype I] [Fintype J] [Fintype Y]
    [DecidableEq I] [DecidableEq X] [DecidableEq Y]
    (f : I → X) (g : J → Y) (A : Matrix J I K) (B : Matrix I J K)
    (P : Matrix Y X K) (Q : Matrix X Y K) (h : B * A = 1)
    (hp : ∀ i l, P l (f i) = emit g (fun r => A r i) l)
    (hq : ∀ j l, Q l (g j) = emit f (fun r => B r j) l)
    (x : X) (i : I) : (Q * P) x (f i) = (1 : Matrix X X K) x (f i) := by
  calc
    _ = ∑ l, emit g (fun r => A r i) l • Q x l := by
      simp only [Matrix.mul_apply,hp,smul_eq_mul,mul_comm]
    _ = ∑ j, A j i • Q x (g j) := emit_sum g _ _
    _ = emit f (fun r => (B * A) r i) x := by
      simp only [hq,emit,smul_eq_mul,Matrix.mul_apply,Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hx : f r = x <;> simp [hx,mul_comm]
    _ = _ := by
      rw [h,emit,Fintype.sum_eq_single i]
      · simp [Matrix.one_apply,eq_comm]
      · intro j hj
        simp [hj]

theorem braid_inverse_word (x : D.Entry F → K)
    (h : ∀ a b e, D.uncrossing F x a b e * D.crossing F x a b e = 1 ∧
      D.crossing F x a b e * D.uncrossing F x a b e = 1)
    (u v : W S) (e : S) :
    ((braid D F u v).comp (unbraid D F u v)).coeff x e = 1 ∧
    ((unbraid D F u v).comp (braid D F u v)).coeff x e = 1 := by
  constructor
  · ext j ⟨a,b,ia,ib,l⟩
    exact emit_inverse
      (fun r => (⟨a,b,ia,ib,r⟩ : WordIx D F (u.tensor v) e))
      (fun r => (⟨b,a,ib,ia,r⟩ : WordIx D F (v.tensor u) e)) _ _
      ((braid D F u v).coeff x e) ((unbraid D F u v).coeff x e)
      (h a b e).1 (fun _ _ => rfl) (fun _ _ => rfl) j l
  · ext j ⟨b,a,ib,ia,l⟩
    exact emit_inverse
      (fun r => (⟨b,a,ib,ia,r⟩ : WordIx D F (v.tensor u) e))
      (fun r => (⟨a,b,ia,ib,r⟩ : WordIx D F (u.tensor v) e)) _ _
      ((unbraid D F u v).coeff x e) ((braid D F u v).coeff x e)
      (h a b e).2 (fun _ _ => rfl) (fun _ _ => rfl) j l

end Inverse

attribute [local implicit_reducible] W.obj Letter.tensor
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S H : Type} [Fintype S] [DecidableEq S] [Ring H] [HopfAlgebra K H]
  {b : Basis ι K H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
  {L : S → Letter.{0} t (read b)} {D : Shape S} {F : Rules S}
  {P : Setup hb hs L D F} {x : D.Entry F → K}

local notation "X" => W.obj hs L hb

theorem right_hexagon_on_display (h : P.Displays x) (a b c : W S) (e : S) :
    (hexRightBlock D F a b c).coeff x e = (hexRightSteps D F a b c).coeff x e := by
  have lhs := ((evaluates_forward h a b c).comp (evaluates_braid h a (b.tensor c))).comp
    (evaluates_forward h b c a)
  have rhs := (((evaluates_braid h a b).left c).comp (evaluates_forward h b a c)).comp
    ((evaluates_braid h a c).right b)
  have eq := physical_hex_right (read_valid _ hb) (X a).A (X b).R (X c).R
  exact lhs.eq_coeff ((congrArg (fun Z => Evaluates P (hexRightSteps D F a b c) x Z) eq).mpr rhs) e

theorem left_hexagon_on_display (h : P.Displays x) (a b c : W S) (e : S) :
    (hexLeftBlock D F a b c).coeff x e = (hexLeftSteps D F a b c).coeff x e := by
  have lhs := ((evaluates_backward h a b c).comp (evaluates_braid h (a.tensor b) c)).comp
    (evaluates_backward h c a b)
  have rhs := (((evaluates_braid h b c).right a).comp (evaluates_backward h a c b)).comp
    ((evaluates_braid h a c).left b)
  have eq := physical_hex_left (read_valid _ hb) (X a).A (X b).A (X c).R
  exact lhs.eq_coeff ((congrArg (fun Z => Evaluates P (hexLeftSteps D F a b c) x Z) eq).mpr rhs) e

end LeanK6.Tree.WordRoute

namespace LeanK6.Simple.Data

open LeanK6.Power.Half LeanK6.GroundField Matrix Module
open LeanK6.Exhaust LeanK6.Tree LeanK6.Tree.WordRoute LeanK6.Closure

variable {K H ι S : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
  {t : Table ι} {b : Basis ι K H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
  [Fintype S] [DecidableEq S] (T : Data b hb hs S) [CharZero K]

theorem closure_right_hexagon (a b c : W S) (y : T.shape.Entry T.rules → K)
    (hy : OnClosure T.rules.n T.shape.src T.shape.tgt T.tuple y) (e : S) :
    (hexRightBlock T.shape T.rules a b c).coeff y e =
      (hexRightSteps T.shape T.rules a b c).coeff y e :=
  T.wordRoutes_closure _ _ (fun g hg => right_hexagon_on_display (T.markedWordGauge_displays g hg) a b c) y hy e

theorem closure_left_hexagon (a b c : W S) (y : T.shape.Entry T.rules → K)
    (hy : OnClosure T.rules.n T.shape.src T.shape.tgt T.tuple y) (e : S) :
    (hexLeftBlock T.shape T.rules a b c).coeff y e =
      (hexLeftSteps T.shape T.rules a b c).coeff y e :=
  T.wordRoutes_closure _ _ (fun g hg => left_hexagon_on_display (T.markedWordGauge_displays g hg) a b c) y hy e

end LeanK6.Simple.Data
end
