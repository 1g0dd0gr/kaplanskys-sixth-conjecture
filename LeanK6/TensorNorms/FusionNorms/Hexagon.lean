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

public import LeanK6.Divisibility.TensorProducts.Turn

@[expose] public section

noncomputable section
namespace LeanK6.Power.Half.Double.Fus.Tail
open LeanK6.GroundField Matrix
open scoped Kronecker
set_option maxHeartbeats 450000
variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {t : Table ι} {x : Slot ι → K}
  {V W U Z : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype Z]
  [DecidableEq V] [DecidableEq W] [DecidableEq U] [DecidableEq Z]

theorem cross_tensor_source (h : Valid t x) (D : Coaction x V) (J : Coaction x W)
    (Y : Action t K U) (y : U) (d : V) (j : W) (d' : V) (j' : W) (y' : U) :
    cross (D.tensor h J) Y (y,d,j) ((d',j'),y') =
       ∑ z, cross D Y (y,d) (d',z) * cross J Y (z,j) (j',y') := by
  simp only [cross,Matrix.of_apply,Coaction.tensor,combine_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.kronecker_apply,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => enter [2,z]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  trans D.mat i d d' * J.mat b j j' * (Y.mat i * Y.mat b) y y'
  · rw [Y.mul]
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  · rw [Matrix.mul_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring

theorem cross_tensor_target (h : Valid t x) (D : Coaction x V) (P : Action t K Z)
    (Y : Action t K U) (p : Z) (y : U) (d : V) (d' : V) (p' : Z) (y' : U) :
    cross D (P.tensor h Y) ((p,y),d) (d',p',y') =
      ∑ z, cross D Y (y,d) (z,y') * cross D P (p,z) (d',p') := by
  simp only [cross,Matrix.of_apply,Action.tensor,combine_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.kronecker_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  trans P.mat i p p' * Y.mat b y y' * (D.mat b * D.mat i) d d'
  · rw [D.coassoc]
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  · rw [Matrix.mul_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring

def move (h : Valid t x) (D : Coaction x V) (J : Coaction x W)
    (_P : Action t K Z) (Y : Action t K U) : Matrix ((Z × U) × (V × W)) ((Z × V) × (W × U)) K :=
  Matrix.of fun a b =>
    (1 : Matrix Z Z K) a.1.1 b.1.1 * cross (D.tensor h J) Y (a.1.2,a.2) ((b.1.2,b.2.1),b.2.2)

def spread (h : Valid t x) (D : Coaction x V) (_J : Coaction x W)
    (P : Action t K Z) (Y : Action t K U) : Matrix ((Z × U) × (V × W)) ((V × Z) × (U × W)) K :=
  Matrix.of fun a b =>
    cross D (P.tensor h Y) (a.1,a.2.1) (b.1.1,b.1.2,b.2.1) * (1 : Matrix W W K) a.2.2 b.2.2

theorem move_eq (h : Valid t x) (D : Coaction x V) (J : Coaction x W)
    (P : Action t K Z) (Y : Action t K U) :
    move h D J P Y * (cross D P ⊗ₖ (1 : Matrix (W × U) (W × U) K)) =
      spread h D J P Y * ((1 : Matrix (V × Z) (V × Z) K) ⊗ₖ cross J Y) := by
  ext ⟨⟨p,y⟩,⟨d,j⟩⟩ ⟨⟨d',p'⟩,⟨j',y'⟩⟩
  simp only [move,spread,Matrix.mul_apply,Matrix.of_apply,Matrix.kronecker_apply,
    Matrix.one_apply,Fintype.sum_prod_type,Prod.mk.injEq,ite_and,ite_mul,mul_ite,
    zero_mul,mul_zero,one_mul,mul_one]
  simp
  simp only [cross_tensor_source,cross_tensor_target,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem move_retreat (h : Valid t x) {s : ι → ι → K} (hs : ReverseLaw t x s)
    (D : Coaction x V) (J : Coaction x W) (P : Action t K Z) (Y : Action t K U) :
    move h D J P Y * (cross D P ⊗ₖ inverseCross J Y s) = spread h D J P Y := by
  have e := congrArg (fun f => f * ((1 : Matrix (V × Z) (V × Z) K) ⊗ₖ inverseCross J Y s))
    (move_eq h D J P Y)
  rw [Matrix.mul_assoc,Matrix.mul_assoc (spread _ _ _ _ _),← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,Matrix.one_mul,inverse_right J Y hs,
    Matrix.one_kronecker_one,Matrix.mul_one] at e
  exact e

omit [Fintype W] [Fintype Z] [DecidableEq W] [DecidableEq Z] in
theorem mul_one_perm (e : W ≃ U) (A : Matrix Z (V × U) K) (z : Z) (w : V × W) :
    (A * ((1 : Matrix V V K) ⊗ₖ perm K e)) z w = A z (w.1,e w.2) := by
  simp [Matrix.mul_apply,perm,Matrix.one_apply,Fintype.sum_prod_type,mul_ite]

omit [Fintype U] [Fintype Z] [DecidableEq W] [DecidableEq Z] in
theorem one_perm_mul (e : W ≃ U) (A : Matrix (V × W) Z K) (w : V × U) (z : Z) :
    (((1 : Matrix V V K) ⊗ₖ perm K e) * A) w z = A (w.1,e.symm w.2) z := by
  classical
  have eq (i : W) : w.2 = e i ↔ i = e.symm w.2 := by
    rw [eq_comm (a := w.2), Equiv.eq_symm_apply]
  have hf (v : V) (a : W) :
      ((1 : Matrix V V K) ⊗ₖ perm K e) w (v,a) =
        (if w.1 = v then (1 : K) else 0) * (if a = e.symm w.2 then 1 else 0) := by
    change (1 : Matrix V V K) w.1 v * (if w.2 = e a then 1 else 0) = _
    simp only [Matrix.one_apply,eq]
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [hf]
  simp [ite_mul,mul_ite]

theorem spread_perms (h : Valid t x) (D : Coaction x V) (J : Coaction x W)
    (P : Action t K Z) (Y : Action t K U) :
    perm K (Equiv.prodAssoc (Z × U) V W) *
      ((cross D (P.tensor h Y) ⊗ₖ (1 : Matrix W W K)) *
        (perm K (Equiv.prodAssoc V (Z × U) W).symm *
          (((1 : Matrix V V K) ⊗ₖ perm K (Equiv.prodAssoc Z U W).symm) *
            perm K (Equiv.prodAssoc V Z (U × W))))) = spread h D J P Y := by
  rw [← Matrix.mul_assoc _ (perm _ _) _,← Matrix.mul_assoc _ _ (perm _ _)]
  ext a b
  rw [perm_mul_entry,mul_perm_entry,mul_one_perm,mul_perm_entry,Matrix.kronecker_apply]
  rfl

variable {A B A' B' L R : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [Fintype L] [Fintype R] [DecidableEq A] [DecidableEq B] [DecidableEq A']
    [DecidableEq B'] [DecidableEq L] [DecidableEq R]

def front (K L A B R : Type) [Field K] [Fintype L] [Fintype A] [Fintype B] [Fintype R]
    [DecidableEq L] [DecidableEq A] [DecidableEq B] [DecidableEq R] :
    Matrix (L × (A × B) × R) ((L × A) × (B × R)) K :=
  ((1 : Matrix L L K) ⊗ₖ perm K (Equiv.prodAssoc A B R).symm) *
    perm K (Equiv.prodAssoc L A (B × R))

theorem front_natural (f : Matrix A' A K) (g : Matrix B' B K) :
    front K L A' B' R * (((1 : Matrix L L K) ⊗ₖ f) ⊗ₖ (g ⊗ₖ (1 : Matrix R R K))) =
      ((1 : Matrix L L K) ⊗ₖ ((f ⊗ₖ g) ⊗ₖ (1 : Matrix R R K))) * front K L A B R := by
  rw [front,front,Matrix.mul_assoc,← Matrix.mul_assoc _ _ (perm _ _)]
  ext a b
  rw [one_perm_mul,perm_mul_entry,mul_perm_entry,mul_one_perm]
  change (1 : Matrix L L K) a.1 b.1.1 * f a.2.1.1 b.1.2 *
      (g a.2.1.2 b.2.1 * (1 : Matrix R R K) a.2.2 b.2.2) =
    (1 : Matrix L L K) a.1 b.1.1 * (f a.2.1.1 b.1.2 * g a.2.1.2 b.2.1 *
      (1 : Matrix R R K) a.2.2 b.2.2)
  simp only [mul_assoc]

theorem regroup_move (h : Valid t x) {s : ι → ι → K} (hs : ReverseLaw t x s)
    (D : Coaction x V) (J : Coaction x W) (P : Action t K Z) (Y : Action t K U) :
    (((1 : Matrix L L K) ⊗ₖ (move h D J P Y ⊗ₖ (1 : Matrix R R K))) *
        front K L (Z × V) (W × U) R) *
        (((1 : Matrix L L K) ⊗ₖ cross D P) ⊗ₖ (inverseCross J Y s ⊗ₖ (1 : Matrix R R K))) =
      ((1 : Matrix L L K) ⊗ₖ (spread h D J P Y ⊗ₖ (1 : Matrix R R K))) *
        front K L (V × Z) (U × W) R := by
  rw [Matrix.mul_assoc,front_natural,← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.one_mul,move_retreat h hs]

def gather (V W U Z R : Type) : (((Z × V) × (W × U)) × R) ≃ (Z × (V × W) × (U × R)) where
  toFun a := (a.1.1.1,(a.1.1.2,a.1.2.1),a.1.2.2,a.2)
  invFun a := (((a.1,a.2.1.1),(a.2.1.2,a.2.2.1)),a.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def forward (h : Valid t x) (D : Coaction x V) (J : Coaction x W)
    (_P : Action t K Z) (Y : Action t K U) (T : Action t K R) :=
  ((1 : Matrix Z Z K) ⊗ₖ cross (D.tensor h J) (Y.tensor h T)) * perm K (gather V W U Z R)

theorem forward_eq (h : Valid t x) (D : Coaction x V) (J : Coaction x W)
    (P : Action t K Z) (Y : Action t K U) (T : Action t K R) :
    perm K (Equiv.prodAssoc Z U (R × V × W)) *
      (((1 : Matrix (Z × U) (Z × U) K) ⊗ₖ cross (D.tensor h J) T) *
        perm K (Equiv.prodAssoc (Z × U) (V × W) R)) *
      (move h D J P Y ⊗ₖ (1 : Matrix R R K)) =
      ((1 : Matrix Z Z K) ⊗ₖ perm K (Equiv.prodAssoc U R (V × W))) * forward h D J P Y T := by
  ext ⟨p,y,r,d,j⟩ ⟨⟨⟨p',d'⟩,⟨j',y'⟩⟩,r'⟩
  rw [Matrix.mul_assoc,perm_mul_entry,one_perm_mul,forward,mul_perm_entry]
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type,mul_perm_entry,Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply,gather,Equiv.coe_fn_mk,Matrix.kronecker_apply,move,
    Matrix.of_apply,Matrix.one_apply,Prod.mk.injEq,ite_and,ite_mul,mul_ite,zero_mul,
    mul_zero,one_mul,mul_one,cross_tensor_target]
  simp

theorem gather_perms :
    ((1 : Matrix Z Z K) ⊗ₖ perm K (Equiv.prodAssoc (V × W) U R)) *
      (perm K (Equiv.prodAssoc Z ((V × W) × U) R) *
        ((((1 : Matrix Z Z K) ⊗ₖ perm K (Equiv.prodAssoc V W U).symm) *
          perm K (Equiv.prodAssoc Z V (W × U))) ⊗ₖ (1 : Matrix R R K))) =
      perm K (gather V W U Z R) := by
  ext ⟨p,⟨d,j⟩,y,r⟩ ⟨⟨⟨p',d'⟩,⟨j',y'⟩⟩,r'⟩
  rw [one_perm_mul,perm_mul_entry,Matrix.kronecker_apply,mul_perm_entry]
  simp [perm,Equiv.prodAssoc,Matrix.one_apply,gather,ite_and,mul_ite,ite_mul]
  split_ifs <;> simp_all

theorem forward_natural (h : Valid t x) (D : Coaction x V) (J : Coaction x W)
    (P : Action t K Z) (Y : Action t K U) (T : Action t K R)
    (Y' : Action t K A) (T' : Action t K B)
    (f : Matrix (A × B) (U × R) K)
    (hf : ∀ i, f * (Y.tensor h T).mat i = (Y'.tensor h T').mat i * f) :
    ((1 : Matrix Z Z K) ⊗ₖ (f ⊗ₖ (1 : Matrix (V × W) (V × W) K))) *
      forward h D J P Y T = forward h D J P Y' T' *
        (perm K (gather V W A Z B).symm * ((1 : Matrix Z Z K) ⊗ₖ
          ((1 : Matrix (V × W) (V × W) K) ⊗ₖ f)) * perm K (gather V W U Z R)) := by
  have e : perm K (gather V W A Z B) * perm K (gather V W A Z B).symm = 1 := by
    ext a b
    rw [mul_perm_entry]
    simp [perm,Matrix.one_apply]
  rw [forward,forward,← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.one_mul,
    natural_second _ f hf,Matrix.mul_assoc (_ ⊗ₖ _) (perm _ _) _,← Matrix.mul_assoc (perm _ _) _ (perm _ _),
    ← Matrix.mul_assoc (perm _ _) (perm _ _) _,e,Matrix.one_mul,
    ← Matrix.mul_assoc _ _ (perm _ _),← Matrix.mul_kronecker_mul,Matrix.one_mul]

def behind (h : Valid t x) (D : Coaction x V) (J : Coaction x W)
    (_P : Action t K Z) (_Y : Action t K U) (T : Action t K R) :=
  perm K (Equiv.prodAssoc Z U (R × V × W)) *
      (((1 : Matrix (Z × U) (Z × U) K) ⊗ₖ cross (D.tensor h J) T) *
        perm K (Equiv.prodAssoc (Z × U) (V × W) R))

theorem right_commutes (h : Valid t x) {s : ι → ι → K} (hs : ReverseLaw t x s)
    (D : Coaction x V) (J : Coaction x W) (P : Action t K Z)
    (Y : Action t K U) (T : Action t K R) :
    (((1 : Matrix L L K) ⊗ₖ (((1 : Matrix Z Z K) ⊗ₖ perm K (Equiv.prodAssoc U R (V × W))) *
      forward h D J P Y T)) * front K L (Z × V) (W × U) R) *
        (((1 : Matrix L L K) ⊗ₖ cross D P) ⊗ₖ (inverseCross J Y s ⊗ₖ (1 : Matrix R R K))) =
      ((1 : Matrix L L K) ⊗ₖ (behind h D J P Y T *
        (spread h D J P Y ⊗ₖ (1 : Matrix R R K)))) * front K L (V × Z) (U × W) R := by
  have fact {A B : Type} [Fintype A] (f : Matrix A B K)
      {C : Type} (g : Matrix C A K) :
      (1 : Matrix L L K) ⊗ₖ (g * f) =
        ((1 : Matrix L L K) ⊗ₖ g) * ((1 : Matrix L L K) ⊗ₖ f) := by
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rw [← forward_eq,fact,fact _ (behind _ _ _ _ _ _),Matrix.mul_assoc,Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (front _ _ _ _ _) _,regroup_move h hs,Matrix.mul_assoc]
  rfl

end LeanK6.Power.Half.Double.Fus.Tail
end
