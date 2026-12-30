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
public import LeanK6.TensorNorms.SimpleObjects.MarkedAtomicAssociator
public import LeanK6.TensorNorms.SimpleObjects.MarkedBraidInverses
/-!
The point stabilizer consists of tensorators of the identity functor preserving the
braiding, unit comparison and duality arrows of the marked tuple.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Structure.Shape
open LeanK6.Rigidity LeanK6.IntegralTensors.Orbit LeanK6.Closure Matrix
variable {S k : Type} [Fintype S] [DecidableEq S] [Field k] (D : Shape S) (F : Rules S)

/-- The tensorator acts on each trivalent multiplicity space. Both unit symbols and the
chosen cups and caps are fixed. The intertwining conditions are imposed on the forward
associator and braiding. -/
structure MarkedTensorator (y : D.Entry F → k) (g : GaugeIndex F.n → k) : Prop where
  tensor : F.TensorStructure (D.assoc F y) g
  braided : ∀ a b c, mats F.n g true (b,a,c) * D.crossing F y a b c =
    D.crossing F y a b c * mats F.n g true (a,b,c)
  up : ∀ m i, (∑ j, mats F.n g true (D.label m) i j * D.inclusion F y m j) = D.inclusion F y m i
  down : ∀ m i, (∑ j, D.projection F y m j * mats F.n g false (D.label m) j i) = D.projection F y m i

theorem tensorator_of_fixed (y : D.Entry F → k) (g : GaugeIndex F.n → k)
    (hg : IsGauge F.n g) (hy : transformed F.n D.src D.tgt y g = y) : D.MarkedTensorator F y g := by
  refine ⟨D.tensor_fixed F y g hg hy,?_,?_,?_⟩
  · intro a b c
    have he := D.crossing_move F y g a b c
    rw [hy] at he
    have h := congrArg (fun M => M * mats F.n g true (a,b,c)) he
    have hi : mats F.n g false (a,b,c) * mats F.n g true (a,b,c) = 1 := hg _ false
    rw [Matrix.mul_assoc _ (mats _ _ false _),hi,Matrix.mul_one] at h
    exact h.symm
  · intro m i
    exact ((D.inclusion_move F y g m i).symm.trans (congrArg (fun z => D.inclusion F z m i) hy))
  · intro m i
    exact ((D.projection_move F y g m i).symm.trans (congrArg (fun z => D.projection F z m i) hy))

private theorem inverse_commutes {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Matrix B A k) (V : Matrix A B k) (X : Matrix A A k) (Y : Matrix B B k)
    (hu : U*V=1) (hv : V*U=1) (h : Y*U=U*X) : X*V=V*Y := by
  calc
    X*V = (V*U)*(X*V) := by rw [hv,Matrix.one_mul]
    _ = V * (U*X) * V := by simp only [Matrix.mul_assoc]
    _ = V * (Y*U) * V := by rw [h]
    _ = (V*Y)*(U*V) := by simp only [Matrix.mul_assoc]
    _ = V*Y := by rw [hu,Matrix.mul_one]

private theorem move_commutes {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    (U : Matrix B A k) (X Xi : Matrix A A k) (Y : Matrix B B k)
    (hx : X*Xi=1) (h : Y*U=U*X) : Y*U*Xi=U := by
  rw [h,Matrix.mul_assoc,hx,Matrix.mul_one]

theorem fixed_of_tensorator (y : D.Entry F → k) (g : GaugeIndex F.n → k)
    (h : D.MarkedTensorator F y g)
    (hA : F.LeftInverse (D.assoc F y))
    (hA' : ∀ a b c e, (D.assoc F y).m a b c e * (D.assoc F y).inv a b c e = 1)
    (hB : ∀ a b c, D.uncrossing F y a b c * D.crossing F y a b c = 1 ∧
                     D.crossing F y a b c * D.uncrossing F y a b c = 1) :
    transformed F.n D.src D.tgt y g = y := by
  let z := transformed F.n D.src D.tgt y g
  have left (a b c e : S) : F.leftAct g a b c e * F.leftAct (flip F.n g) a b c e = 1 :=
    action_inverse _ _ _ _ _ fun i => h.tensor.1 i true
  have right (a b c e : S) : F.rightAct g a b c e * F.rightAct (flip F.n g) a b c e = 1 :=
    action_inverse _ _ _ _ _ fun i => h.tensor.1 i true
  have af (a b c e : S) : (D.assoc F z).m a b c e = (D.assoc F y).m a b c e :=
    (D.assoc_move F y g a b c e).trans (move_commutes _ _ _ _ (left _ _ _ _) (h.tensor.2 _ _ _ _))
  have ai (a b c e : S) : (D.assoc F z).inv a b c e = (D.assoc F y).inv a b c e :=
    (D.inv_move F y g a b c e).trans (move_commutes _ _ _ _ (right _ _ _ _) (inverse_commutes _ _ _ _
      (hA' _ _ _ _) (hA _ _ _ _) (h.tensor.2 _ _ _ _)))
  have bf (a b c : S) : D.crossing F z a b c = D.crossing F y a b c :=
    (D.crossing_move F y g a b c).trans (move_commutes _ _ _ _ (h.tensor.1 _ true) (h.braided a b c))
  have bi (a b c : S) : D.uncrossing F z a b c = D.uncrossing F y a b c :=
    (D.uncrossing_move F y g a b c).trans
      (move_commutes _ _ _ _ (h.tensor.1 _ true) (inverse_commutes _ _ _ _ (hB a b c).2 (hB a b c).1 (h.braided a b c)))
  have cu (m i) : D.inclusion F z m i = D.inclusion F y m i := (D.inclusion_move F y g m i).trans (h.up m i)
  have ce (m i) : D.projection F z m i = D.projection F y m i := (D.projection_move F y g m i).trans (h.down m i)
  have Aeq : D.assoc F z = D.assoc F y := by
    cases h₁ : D.assoc F z with
    | mk α β =>
      cases h₂ : D.assoc F y with
      | mk α' β' =>
        simp only [h₁,h₂] at af ai
        exact congrArg₂ Rules.Associator.mk (funext fun a => funext fun b => funext fun c => funext (af a b c))
          (funext fun a => funext fun b => funext fun c => funext (ai a b c))
  have deq : D.decode F z = D.decode F y := by
    unfold decode
    rw [Aeq,funext fun a => funext fun b => funext (bf a b),funext fun a => funext fun b => funext (bi a b),
      funext fun m => funext (cu m),funext fun m => funext (ce m)]
  exact (D.encode_decode F z).symm.trans ((congrArg (D.encode F) deq).trans (D.encode_decode F y))
end LeanK6.Structure.Shape

namespace LeanK6.Simple.Data
open LeanK6.Power.Half LeanK6.GroundField Matrix Module LeanK6.IntegralTensors.Orbit LeanK6.Closure
variable {K H ι S : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} {hb : Fits b t}
    {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
    [Fintype S] [DecidableEq S] (T : Data b hb hs S) [CharZero K]
theorem closure_fixed_iff_marked_tensorator (y : T.shape.Entry T.rules → K)
    (hy : OnClosure T.rules.n T.shape.src T.shape.tgt T.tuple y) (g : GaugeIndex T.rules.n → K) :
    IsGauge T.rules.n g ∧ transformed T.rules.n T.shape.src T.shape.tgt y g = y ↔
      T.shape.MarkedTensorator T.rules y g := by
  obtain ⟨ha,ha'⟩ := T.closure_native_assoc_inverse y hy
  exact ⟨fun h => T.shape.tensorator_of_fixed T.rules y g h.1 h.2,fun h =>
    ⟨h.tensor.1,T.shape.fixed_of_tensorator T.rules y g h ha ha' (T.closure_braid_inverses y hy)⟩⟩
end LeanK6.Simple.Data
