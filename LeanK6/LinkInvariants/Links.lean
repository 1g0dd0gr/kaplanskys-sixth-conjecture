/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
/- Closing a colored braid in the oriented tangle calculus of
`LeanK6.LinkInvariants.FramedLinks`. The trace formula uses the evaluation of a nested
cup and cap. -/
module
public import LeanK6.LinkInvariants.FramedLinks
public import Mathlib.LinearAlgebra.TensorProduct.Matrix

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7800

namespace LeanK6.Divisibility.Closure
open Module TensorProduct
open LeanK6.ColoredSpheres.Braid RibbonOperators LeanK6.GroundField
open LeanK6.IntegralTensors.RegularMeridian
open LeanK6.Statements.Links Ends Tangle
open scoped Kronecker Matrix

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
  {n : ℕ} {d : Fin n → ℕ}
  (e : J ≃ₐ[K] SplitAlg K d) (T : Crossing K J)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := J)))

section Close
variable {C : Type} {N : C → ℕ} (P : ∀ c, J →ₐ[K] Matrix (Fin (N c)) (Fin (N c)) K)

def close {a : Ends C} (f : Tangle C a a) : FramedLink C :=
  Quot.mk _ (cupR a ≫ f ⊠ wires a.turn ≫ capL a)

theorem close_entry {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (M : Matrix A A K) (U : Matrix (A × B) Unit K) (W : Matrix Unit (A × B) K)
    (θ : B ≃ A) (hU : ∀ (x : A) (y : B), U (x,y) () = if x = θ y then 1 else 0)
    (hW : ∀ (x : A) (y : B), W () (x,y) = if x = θ y then 1 else 0) :
    (W * ((M ⊗ₖ (1 : Matrix B B K)) * U)) () () = M.trace := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  change _ = ∑ x, M x x
  conv_rhs => rw [← θ.sum_comp]
  apply Finset.sum_congr rfl
  intro y _
  simp only [hW,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp [Matrix.mul_apply,Fintype.sum_prod_type,hU,Matrix.one_apply,mul_ite]
  rw [Finset.sum_comm]
  simp

theorem cap_cup {a : Ends C} (f : Tangle C a a) :
    value P T hs (cupR a ≫ f ⊠ wires a.turn ≫ capL a) () () =
      (value P T hs f).trace :=
  close_entry (value P T hs f) (value P T hs (cupR a)) (value P T hs (capL a))
    (coords (N:=N) a) (fun x y => value_cupR _ _ _ _ x y ())
    (fun x y => value_capL _ _ _ _ x y ())

theorem close_trace [CharZero K] [∀ i, NeZero (d i)] {a : Ends C} (f : Tangle C a a) :
    (close f).value P T hs e = (value P T hs f).trace := cap_cup T hs P f
end Close

def ends {C : Type} : List C → Ends C
  | [] => empty
  | i::w => Ends.beside (strand i true) (ends w)

abbrev atoms (i : Fin n) := slot e i
abbrev X (p : List (Fin n)) := (word e p).X

def basis : ∀ w : List (Fin n), Basis (V d (ends w)) K (X e w)
  | [] => Basis.singleton Unit K
  | i::w => (Pi.basisFun K (Fin (d i))).tensorProduct (basis w)

variable {p q r : List (Fin n)}

def matrix (p q : List (Fin n)) (f : X e p ≃ₗ[K] X e q) :=
  LinearMap.toMatrix (basis e p) (basis e q) f.toLinearMap

theorem mat_trans (f : X e p ≃ₗ[K] X e q) (g : X e q ≃ₗ[K] X e r) :
    matrix e p r (f.trans g) = matrix e q r g * matrix e p q f :=
  LinearMap.toMatrix_comp (basis e p) (basis e q) (basis e r) _ _

theorem mat_id (w : List (Fin n)) :
    matrix e w w (LinearEquiv.refl K (X e w)) = 1 :=
  LinearMap.toMatrix_id _

theorem mat_inside (i : Fin n) (f : X e p ≃ₗ[K] X e q) :
    matrix e (i::p) (i::q) (inside (letter e) i (p:=p) (q:=q) f) =
      (1 : Matrix (Fin (d i)) (Fin (d i)) K) ⊗ₖ matrix e p q f := by
  change LinearMap.toMatrix ((Pi.basisFun K (Fin (d i))).tensorProduct (basis e p))
    ((Pi.basisFun K (Fin (d i))).tensorProduct (basis e q))
    (TensorProduct.map (LinearMap.id (M := Fin (d i) → K)) f.toLinearMap) = _
  rw [TensorProduct.toMatrix_map, LinearMap.toMatrix_id]
  rfl

theorem atom (i : Fin n) (a : J) (u v : Fin (d i)) :
    (Pi.basisFun K (Fin (d i))).repr
      ((letter e i).act a (Pi.basisFun K (Fin (d i)) v)) u = atoms e i a u v := by
  rw [Pi.basisFun_repr,Pi.basisFun_apply]
  change Matrix.toLinAlgEquiv' (atoms e i a) (Pi.single v 1) u = _
  rw [Matrix.toLinAlgEquiv'_apply,Matrix.mulVec_single]
  simp

def up {C : Type} (i j : C) (w : List C) :
    Tangle C (ends (i::j::w)) (ends (j::i::w)) :=
  assocInv _ _ _ ≫ (over _ _ ⊠ wires (ends w)) ≫ assoc _ _ _

def down {C : Type} (i j : C) (w : List C) :
    Tangle C (ends (j::i::w)) (ends (i::j::w)) :=
  assocInv _ _ _ ≫ (under _ _ ⊠ wires (ends w)) ≫ assoc _ _ _

theorem cons_basis (i : Fin n) (w : List (Fin n)) (u : Fin (d i)) (z : V d (ends w)) :
    basis e (i::w) (u,z) = Pi.basisFun K (Fin (d i)) u ⊗ₜ[K] basis e w z :=
  Basis.tensorProduct_apply _ _ _ _

theorem cons_entry (i : Fin n) (w : List (Fin n)) (x : Fin (d i) → K) (y : X e w)
    (u : Fin (d i)) (z : V d (ends w)) :
    (basis e (i::w)).repr (x ⊗ₜ[K] y) (u,z) =
      (basis e w).repr y z • (Pi.basisFun K (Fin (d i))).repr x u :=
  Basis.tensorProduct_repr_tmul_apply _ _ _ _ _ _

theorem up_matrix (i j : Fin n) (w : List (Fin n)) :
    value (atoms e) T hs (up i j w) =
      matrix e (i::j::w) (j::i::w) (front (letter e) T i j w) := by
  ext ⟨v,u,z⟩ ⟨a,b,c⟩
  rw [up, value, value, value, value, value, value, value,
    Rep.shift_mul, Rep.mul_shift]
  change (Rep.crossing (atoms e i) (atoms e j) T ⊗ₖ
    (1 : Matrix (V d (ends w)) _ K)) ((v,u),z) ((a,b),c) = _
  rw [Matrix.kroneckerMap_apply, Rep.cross_entry, Matrix.one_apply, Finset.sum_mul]
  rw [matrix, LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap]
  rw [cons_basis, cons_basis, front_apply, map_sum, sum_apply]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [cons_entry, cons_entry,
    Basis.repr_self_apply, atom, atom]
  simp only [smul_eq_mul, eq_comm (a:=z) (b:=c)]
  ring

theorem unstack {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : Matrix (B × A) (A × B) K) (g : Matrix (A × B) (B × A) K)
    (h : g * f = 1) :
    let u := Equiv.prodAssoc A B C
    let v := Equiv.prodAssoc B A C
    (Rep.shift K u * ((g ⊗ₖ (1 : Matrix C C K)) * Rep.shift K v.symm)) *
      (Rep.shift K v * ((f ⊗ₖ (1 : Matrix C C K)) * Rep.shift K u.symm)) = 1 := by
  intro u v
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (Rep.shift K v.symm),
    Rep.shift_shift, Matrix.one_mul, ← Matrix.mul_assoc (g ⊗ₖ (1 : Matrix C C K)),
    ← Matrix.mul_kronecker_mul, h, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul]
  exact Rep.shift_shift u.symm

theorem down_matrix (i j : Fin n) (w : List (Fin n)) :
    value (atoms e) T hs (down i j w) =
      matrix e (j::i::w) (i::j::w) (front (letter e) T i j w).symm := by
  let f := front (letter e) T i j w
  have h : value (atoms e) T hs (down i j w) * matrix e _ _ f = 1 := by
    rw [show matrix e (i::j::w) (j::i::w) f = _ from (up_matrix e T hs i j w).symm]
    exact unstack (C:=V d (ends w)) _ _ (Rep.cross_inverse T (atoms e i) (atoms e j) hs)
  have hg : matrix e (i::j::w) (j::i::w) f * matrix e (j::i::w) (i::j::w) f.symm = 1 := by
    rw [← mat_trans,LinearEquiv.symm_trans_self,mat_id]
  calc
    _ = value (atoms e) T hs (down i j w) *
        (matrix e _ _ f * matrix e (j::i::w) (i::j::w) f.symm) := by rw [hg,Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,h,Matrix.one_mul]

def CanDraw (p q : List (Fin n)) (f : X e p ≃ₗ[K] X e q) : Prop :=
  ∃ D : Tangle (Fin n) (ends p) (ends q), value (atoms e) T hs D = matrix e p q f

section
variable {e T hs}

theorem CanDraw.comp {f : X e p ≃ₗ[K] X e q} {g : X e q ≃ₗ[K] X e r}
    (hf : CanDraw e T hs p q f) (hg : CanDraw e T hs q r g) :
    CanDraw e T hs p r (f.trans g) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  exact ⟨u ≫ v, by rw [value,hu,hv,mat_trans]⟩

theorem CanDraw.push (i : Fin n) {f : X e p ≃ₗ[K] X e q}
    (hf : CanDraw e T hs p q f) :
    CanDraw e T hs (i::p) (i::q) (inside (letter e) i (p:=p) (q:=q) f) := by
  obtain ⟨u,hu⟩ := hf
  exact ⟨wires (strand i true) ⊠ u, by rw [value,value,hu,mat_inside]⟩
end

/-- The simultaneous construction of the inverse represents inverse braid letters by
reverse crossings without coupons. -/
theorem draw_both {f : X e p ≃ₗ[K] X e q} (hf : Moves e T (p:=p) (q:=q) f) :
    CanDraw e T hs p q f ∧ CanDraw e T hs q p f.symm := by
  induction hf with
  | refl w =>
    have h : CanDraw e T hs w w (LinearEquiv.refl K _) := ⟨wires _, (mat_id e w).symm⟩
    exact ⟨h,h⟩
  | head i j w =>
    exact ⟨⟨up i j w,up_matrix e T hs i j w⟩,⟨down i j w,down_matrix e T hs i j w⟩⟩
  | push i _ ih => exact ⟨ih.1.push i,ih.2.push i⟩
  | inv _ ih => exact ih.symm
  | cat _ _ ih ik => exact ⟨ih.1.comp ik.1,ik.2.comp ih.2⟩

/-- Realization of the trace as the unnormalized ribbon value of the
closed oriented tangle diagram with its given colors. -/
theorem trace_diagram [CharZero K] [∀ i, NeZero (d i)]
    (w : List (Fin n)) (f : X e w ≃ₗ[K] X e w) (hf : Moves e T (p:=w) (q:=w) f) :
    ∃ L : FramedLink (Fin n), L.value (atoms e) T hs e = LinearMap.trace K _ f.toLinearMap := by
  obtain ⟨D,hD⟩ := (draw_both e T hs hf).1
  refine ⟨close D, ?_⟩
  rw [close_trace,hD,LinearMap.trace_eq_matrix_trace K (basis e w)]
  rfl

end LeanK6.Divisibility.Closure
