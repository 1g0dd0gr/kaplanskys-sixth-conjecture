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
public import LeanK6.TensorNorms.TensorTrees.Cups
public import LeanK6.TensorNorms.TensorTrees.Caps

@[expose] public section
noncomputable section

namespace LeanK6.Tree.WordRoute
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Simple LeanK6.Exhaust LeanK6.Rigidity LeanK6.Structure LeanK6.Closure

attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
  copies Copies.singleton Copies.product Copies.flip
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000
set_option maxRecDepth 3500

variable {S K : Type} [Field K] [Fintype S] [DecidableEq S] (D : Shape S) (F : Rules S)

def directPair (u : W S) (f : ∀ a, Fin (F.n (a,D.dual a,D.unit)) → K)
    (e : S) (z : WordIx D F (u.dual.tensor u) e) (w : WordIx D F .unit e) : K := by
  rcases w with ⟨rfl⟩
  rcases z with ⟨a,c,i,j,r⟩
  exact if hc : c = D.dual a then by
    subst c
    exact if i = j then f a r else 0
  else 0

theorem directPair_regular (u : W S)
    (f : (D.Entry F → K) → ∀ a, Fin (F.n (a,D.dual a,D.unit)) → K)
    (hf : ∀ a r, Regular fun x => f x a r)
    (e : S) (z : WordIx D F (u.dual.tensor u) e) (w : WordIx D F .unit e) :
    Regular fun x => directPair D F u (f x) e z w := by
  rcases w with ⟨rfl⟩
  rcases z with ⟨a,c,i,j,r⟩
  by_cases hc : c = D.dual a
  · subst c
    by_cases hi : i = j
    · simpa [directPair,hi] using hf a r
    · simp [directPair,hi]
      exact reg_const _
  · simp [directPair,hc]
    exact reg_const _

def cup (u : W S) : WordRoute (K := K) D F .unit (u.dual.tensor u) where
  coeff x e := Matrix.of (directPair D F u (fun a => D.inclusion F x (.cup a)) e)
  regular e j i := directPair_regular D F u (fun x a => D.inclusion F x (.cup a))
    (fun _ _ => reg_entry _) e j i

def capLeft (u : W S) : WordRoute (K := K) D F (u.dual.tensor u) .unit where
  coeff x e := Matrix.of (directPair D F u (fun a => D.projection F x (.cup a)) e) |>.transpose
  regular e i j := directPair_regular D F u (fun x a => D.projection F x (.cup a))
    (fun _ _ => reg_entry _) e j i

def reversePair (u : W S) (f : ∀ a, Fin (F.n (D.dual a,a,D.unit)) → K)
    (e : S) (z : WordIx D F (u.tensor u.dual) e) (w : WordIx D F .unit e) : K := by
  rcases w with ⟨rfl⟩
  rcases z with ⟨c,a,j,i,r⟩
  exact if hc : c = D.dual a then by
    subst c
    exact if i = j then f a r else 0
  else 0

theorem reversePair_regular (u : W S)
    (f : (D.Entry F → K) → ∀ a, Fin (F.n (D.dual a,a,D.unit)) → K)
    (hf : ∀ a r, Regular fun x => f x a r)
    (e : S) (z : WordIx D F (u.tensor u.dual) e) (w : WordIx D F .unit e) :
    Regular fun x => reversePair D F u (f x) e z w := by
  rcases w with ⟨rfl⟩
  rcases z with ⟨c,a,j,i,r⟩
  by_cases hc : c = D.dual a
  · subst c
    by_cases hi : i = j
    · simpa [reversePair,hi] using hf a r
    · simp [reversePair,hi]
      exact reg_const _
  · simp [reversePair,hc]
    exact reg_const _

def cupLeft (u : W S) : WordRoute (K := K) D F .unit (u.tensor u.dual) where
  coeff x e := Matrix.of (reversePair D F u (fun a => D.inclusion F x (.opposite a)) e)
  regular e j i := reversePair_regular D F u (fun x a => D.inclusion F x (.opposite a))
    (fun _ _ => reg_entry _) e j i

def cap (u : W S) : WordRoute (K := K) D F (u.tensor u.dual) .unit where
  coeff x e := Matrix.of (reversePair D F u (fun a => D.projection F x (.opposite a)) e) |>.transpose
  regular e i j := reversePair_regular D F u (fun x a => D.projection F x (.opposite a))
    (fun _ _ => reg_entry _) e j i


variable {D F} {H ι : Type} [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
  {t : Table ι} {b : Basis ι K H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
  {L : S → Letter.{0} t (read b)} {P : Setup hb hs L D F} {x : D.Entry F → K}

local notation "X" => W.obj hs L hb

theorem evaluates_from_parts {u v : W S} (R : WordRoute (K := K) D F u v)
    (A : Matrix (X v).V (X u).V K) (ha : A ∈ Maps (X u) (X v))
    (hp : ∀ e j i, (P.atWord u).part (P.atWord v) A e j i = R.coeff x e j i • 1) :
    Evaluates P R x A := by
  intro e i
  apply (P.atWord v).expand_column P.family e (Maps.comp ha ((P.atWord u).hu e i))
  intro j
  rw [← Matrix.mul_assoc]
  exact hp e j i

theorem eval_cup (h : P.Displays x) (u : W S) :
    Evaluates P (cup D F u) x (Duality.cup K (X u).V) := by
  apply evaluates_from_parts _ _ (P.legal (.cup (.atom (X u))))
  rintro e ⟨a,c,i,j,r⟩ ⟨rfl⟩
  by_cases hc : c = D.dual a
  · subst c
    by_cases hi : i = j
    · subst j
      simpa [cup,directPair] using h.cup_on u a i r
    · have hz := P.cup_off u a (D.dual a) i j r
        (by rw [(P.atWord u).dual, ite_eq_right (Ne.symm hi)])
      simpa [cup,directPair,hi] using hz
  · have hz := P.cup_off u a c i j r
      ((P.atWord u).disjoint P.family c (D.dual a) hc j i)
    simpa [cup,directPair,hc] using hz

theorem eval_capLeft (h : P.Displays x) (u : W S) :
    Evaluates P (capLeft D F u) x (Duality.cap K (X u).V) := by
  apply evaluates_from_parts _ _ (P.legal (.capLeft (.atom (X u))))
  rintro e ⟨rfl⟩ ⟨a,c,i,j,r⟩
  by_cases hc : c = D.dual a
  · subst c
    by_cases hi : i = j
    · subst j
      simpa [capLeft,directPair,Matrix.transpose_apply] using h.capLeft_on u a i r
    · have hz := P.capLeft_off u a (D.dual a) i j r
        (by rw [(P.atWord u).dual, ite_eq_right hi])
      simpa [capLeft,directPair,hi,Matrix.transpose_apply] using hz
  · have hz := P.capLeft_off u a c i j r
      ((P.atWord u).disjoint P.family (D.dual a) c (Ne.symm hc) i j)
    simpa [capLeft,directPair,hc,Matrix.transpose_apply] using hz

theorem eval_cupLeft (h : P.Displays x) (u : W S) :
    Evaluates P (cupLeft D F u) x (Duality.cup K (X u).V) := by
  apply evaluates_from_parts _ _ (P.legal (.cupLeft (.atom (X u))))
  rintro e ⟨c,a,j,i,r⟩ ⟨rfl⟩
  by_cases hc : c = D.dual a
  · subst c
    by_cases hi : i = j
    · subst j
      simpa [cupLeft,reversePair] using h.cupLeft_on u a i r
    · have hz := P.cupLeft_off u a (D.dual a) i j r
        (by rw [(P.atWord u).dual, ite_eq_right (Ne.symm hi)])
      simpa [cupLeft,reversePair,hi] using hz
  · have hz := P.cupLeft_off u a c i j r
      ((P.atWord u).disjoint P.family c (D.dual a) hc j i)
    simpa [cupLeft,reversePair,hc] using hz

theorem eval_cap (h : P.Displays x) (u : W S) :
    Evaluates P (cap D F u) x (Duality.cap K (X u).V) := by
  apply evaluates_from_parts _ _ (P.legal (.cap (.atom (X u))))
  rintro e ⟨rfl⟩ ⟨c,a,j,i,r⟩
  by_cases hc : c = D.dual a
  · subst c
    by_cases hi : i = j
    · subst j
      simpa [cap,reversePair,Matrix.transpose_apply] using h.cap_on u a i r
    · have hz := P.cap_off u a (D.dual a) i j r
        (by rw [(P.atWord u).dual, ite_eq_right hi])
      simpa [cap,reversePair,hi,Matrix.transpose_apply] using hz
  · have hz := P.cap_off u a c i j r
      ((P.atWord u).disjoint P.family (D.dual a) c (Ne.symm hc) i j)
    simpa [cap,reversePair,hc,Matrix.transpose_apply] using hz

end LeanK6.Tree.WordRoute
end
