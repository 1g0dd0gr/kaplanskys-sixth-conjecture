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
public import LeanK6.TensorNorms.SimpleObjects.Package
public import LeanK6.InvariantTensors.StructureConstants.Polynomial
/-!
The two inverse braid equations on the marked structure extend to its orbit closure by
polynomiality.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Simple
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Fusion LeanK6.Rigidity LeanK6.Structure LeanK6.Flag.TensorSlots
open LeanK6.IntegralTensors.Orbit LeanK6.Closure
open scoped Kronecker
attribute [local implicit_reducible] Letter.tensor Letter.empty State.contra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def channel {K ι S : Type} [Field K] [Fintype ι] {t : Table ι} {x : Slot ι → K}
    [Fintype S] [DecidableEq S] {L : S → Letter.{0} t x} {X Y : Letter.{0} t x}
    (P : Decomp L X) (Q : Decomp L Y) (H : Family L) (a : S) (f : Matrix Y.V X.V K) :
    Matrix (Fin (Q.n a)) (Fin (P.n a)) K :=
  Matrix.of fun i j => (Q.p a i * (f * P.u a j)) (Decomp.point H a) (Decomp.point H a)

private theorem channel_inverse {K ι S : Type} [Field K] [Fintype ι] {t : Table ι} {x : Slot ι → K}
    [Fintype S] [DecidableEq S] {L : S → Letter.{0} t x} {X Y : Letter.{0} t x}
    (P : Decomp L X) (Q : Decomp L Y) (H : Family L) (a : S) (f : Matrix Y.V X.V K)
    (g : Matrix X.V Y.V K) (hf : f ∈ Maps X Y) (hg : g*f=1) :
    channel Q P H a g * channel P Q H a f = 1 := by
  ext i j
  let v : Maps (L a) Y := ⟨f * P.u a j,Maps.comp hf (P.hu a j)⟩
  have hv := congrArg Subtype.val (Q.col_expand H a v)
  rw [Submodule.coe_sum] at hv
  change ∑ h, (channel P Q H a f h j) • Q.u a h = f * P.u a j at hv
  let b := Decomp.point H a
  have he := congrArg (fun N => (P.p a i * (g * N)) b b) hv
  simp only [Matrix.mul_sum,Matrix.mul_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at he
  rw [← Matrix.mul_assoc g,hg,Matrix.one_mul,P.dual] at he
  rw [Matrix.mul_apply]
  calc
    _ = ∑ h, channel P Q H a f h j * (P.p a i * (g * Q.u a h)) b b := Finset.sum_congr rfl fun h _ => mul_comm _ _
    _ = _ := by
      by_cases hij : i=j <;> simp [hij,Matrix.one_apply] at he ⊢ <;> exact he

namespace Data
variable {K H ι S : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} {hb : Fits b t}
    {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
    [Fintype S] [DecidableEq S] (T : Data b hb hs S) [CharZero K]

theorem actual_braid_inverses (a c d : S) :
    T.shape.uncrossing T.rules T.tuple a c d * T.shape.crossing T.rules T.tuple a c d = 1 ∧
    T.shape.crossing T.rules T.tuple a c d * T.shape.uncrossing T.rules T.tuple a c d = 1 := by
  change (T.shape.decode T.rules T.tuple).B' a c d * (T.shape.decode T.rules T.tuple).B a c d = 1 ∧
    (T.shape.decode T.rules T.tuple).B a c d * (T.shape.decode T.rules T.tuple).B' a c d = 1
  rw [tuple,T.shape.decode_encode]
  exact ⟨channel_inverse (T.decomp a c) (T.decomp c a) T.family d _ _ (T.over_mem a c)
      (inverse_left (T.L a).A (T.L c).R (read_reverse b hb hs)),
    channel_inverse (T.decomp c a) (T.decomp a c) T.family d _ _ (T.under_mem a c)
      (inverse_right (T.L a).A (T.L c).R (read_reverse b hb hs))⟩

private theorem conjugated_product {k A B : Type} [Field k] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (g gi : Matrix A A k) (h hi : Matrix B B k)
    (b : Matrix B A k) (c : Matrix A B k) (hg : g*gi=1) (hh : hi*h=1) (hbc : c*b=1) :
    (g*c*hi)*(h*b*gi)=1 := by
  calc
    _ = g * (c * (hi*h) * b) * gi := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hh,Matrix.mul_one,hbc,Matrix.mul_one,hg]

theorem closure_braid_inverses (y : T.shape.Entry T.rules → K)
    (hy : OnClosure T.rules.n T.shape.src T.shape.tgt T.tuple y) (a c d : S) :
    T.shape.uncrossing T.rules y a c d * T.shape.crossing T.rules y a c d = 1 ∧
    T.shape.crossing T.rules y a c d * T.shape.uncrossing T.rules y a c d = 1 := by
  let D := T.shape
  let F := T.rules
  let x := T.tuple
  have hu : RegularMat (k := K) (fun q => D.uncrossing F q a c d) := fun _ _ => reg_entry _
  have ho : RegularMat (k := K) (fun q => D.crossing F q a c d) := fun _ _ => reg_entry _
  have he (g : GaugeIndex F.n → K) (hg : IsGauge F.n g) :
      let q := transformed F.n D.src D.tgt x g
      D.uncrossing F q a c d * D.crossing F q a c d = 1 ∧
      D.crossing F q a c d * D.uncrossing F q a c d = 1 := by
    dsimp only
    rw [D.uncrossing_move,D.crossing_move]
    obtain ⟨l,r⟩ := T.actual_braid_inverses a c d
    exact ⟨conjugated_product _ _ _ _ _ _ (hg _ true) (hg _ false) l,
           conjugated_product _ _ _ _ _ _ (hg _ true) (hg _ false) r⟩
  constructor
  · ext i j
    exact hy.identity ((hu.mul ho) i j) fun g hg => congrArg (fun M => M i j) (he g hg).1
  · ext i j
    exact hy.identity ((ho.mul hu) i j) fun g hg => congrArg (fun M => M i j) (he g hg).2
end Data
end LeanK6.Simple
