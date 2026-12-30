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
public import LeanK6.InvariantTensors.StructureConstants.MarkedReducedGenericFibre
public import LeanK6.InvariantTensors.StructureConstants.Extend
public import Mathlib.LinearAlgebra.Dual.Lemmas
/-!
The geometric generic fibres for the closed point and the original point have equal
dimension. Applying linear functionals to polynomial coefficients extends the closure
condition to the common field.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Structure.Shape
open LeanK6.Rigidity LeanK6.IntegralTensors.Orbit LeanK6.Closure Split MvPolynomial LeanK6.Fusion
variable {S k : Type} [Fintype S] [DecidableEq S] [Field k] (D : Shape S) (F : Rules S)

private theorem coefficient_projection {E J : Type} [Field E] [Algebra k E] (l : E →ₗ[k] k)
    (P : MvPolynomial J E) : ∃ Q : MvPolynomial J k, ∀ v : J → k,
      l (eval (algebraMap k E ∘ v) P) = eval v Q := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨C (l a),fun v => by rw [eval_C,eval_C]⟩
  | add P Q hp hq =>
    obtain ⟨p,hp⟩ := hp
    obtain ⟨q,hq⟩ := hq
    exact ⟨p+q,fun v => by rw [map_add,map_add,map_add,hp,hq]⟩
  | mul_X P i hp =>
    obtain ⟨p,hp⟩ := hp
    refine ⟨p*X i,fun v => ?_⟩
    rw [map_mul (eval _) P, map_mul (eval _) p,eval_X,eval_X,Function.comp_apply,mul_comm _ (algebraMap k E _),
        ← Algebra.smul_def,map_smul,hp,smul_eq_mul,mul_comm]

theorem markedOnClosure_extend {E : Type} [Field E] (κ : k →+* E)
    (x y : D.Entry F → k) (h : OnClosure F.n D.src D.tgt x y) :
    OnClosure F.n D.src D.tgt (κ ∘ x) (κ ∘ y) := by
  letI := κ.toAlgebra
  intro P hp
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro l
  obtain ⟨Q,hQ⟩ := coefficient_projection l P
  change l (eval (algebraMap k E ∘ y) P) = 0
  rw [hQ]
  apply h
  intro g hg
  have hκ : IsGauge F.n (κ ∘ g) := by
    intro i b
    change κ.mapMatrix (matrixAt F.n g i b) * κ.mapMatrix (matrixAt F.n g i (!b)) = 1
    rw [← map_mul,hg,map_one]
  rw [← hQ]
  have hm : κ ∘ transformed F.n D.src D.tgt x g =
      transformed F.n D.src D.tgt (κ ∘ x) (κ ∘ g) := mixed_field F.n D.src D.tgt κ x g
  change l (eval (κ ∘ transformed F.n D.src D.tgt x g) P) = 0
  rw [hm,hp _ hκ,map_zero]

private theorem fits_extended {E : Type} [Field E] (κ : k →+* E)
    {V : S → Type} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    (T : Trivalent F V k) (x : D.Entry F → k) (h : T.Fits (D.assoc F x)) :
    (extendTrivalent κ T).Fits (D.assoc F (κ ∘ x)) := by
  constructor
  · intro a b c d i
    have hm := congrArg (fun M => M.map κ) (h.left a b c d i)
    simp only [Trivalent.L,Trivalent.R,send_submatrix,Matrix.map_mul,Ultra.map_tensor,
        send_one,send_sum,send_smul] at hm
    exact hm
  · intro a b c d i j
    have hm := congrArg (fun M => M.map κ) (h.dual a b c d i j)
    simp only [Trivalent.Q,Trivalent.R,send_submatrix,Matrix.map_mul,Ultra.map_tensor,
        send_one,send_sum,send_smul] at hm
    exact hm

theorem common_geometric_fibre_dimension [CharZero k]
    {V : S → Type} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    (T : Trivalent F V k) (x : D.Entry F → k)
    (ht : T.Fits (D.assoc F x)) (hc : ∀ m, D.bubble F x m ≠ 0)
    (y : D.Entry F → k) (hy : OnClosure F.n D.src D.tgt x y) :
    ringKrullDim (D.orbitTensorRing F x) = ringKrullDim (D.orbitTensorRing F y) := by
  let Ω := GaugeOmega F k
  let κ := (genericGaugeMap F).comp (inc F.n k)
  letI : CharZero Ω := charZero_of_injective_ringHom κ.injective
  let T' := extendTrivalent κ T
  have h' := fits_extended D F κ T x ht
  have hc' (m) : D.bubble F (κ ∘ x) m ≠ 0 := by
    have hmap : D.bubble F (κ ∘ x) m = κ (D.bubble F x m) := by
      simp only [bubble,Matrix.mul_apply,map_sum,map_mul]
      rfl
    exact hmap ▸ (map_ne_zero κ).mpr (hc m)
  have hself : OnClosure F.n D.src D.tgt (κ ∘ x) (κ ∘ x) := by
    intro P h
    have hh := h _ (identity_ok F.n (K := Ω))
    rwa [transformed_id] at hh
  have hy' := D.markedOnClosure_extend F κ x y hy
  exact (D.genericFibre_dimension F x).trans <| (D.marked_stabilizer_point_dimension F T' (κ ∘ x) h' hc' _ hself).trans <|
    ((D.marked_stabilizer_point_dimension F T' (κ ∘ x) h' hc' _ hy').symm.trans (D.genericFibre_dimension F y).symm)

end LeanK6.Structure.Shape
