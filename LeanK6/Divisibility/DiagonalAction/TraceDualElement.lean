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
public import LeanK6.Divisibility.DiagonalAction.ProductPairing
public import LeanK6.Divisibility.DiagonalAction.ActionStandard

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.EndComparison
open LeanK6.GroundField Module Matrix LeanK6.Power.Half
open LeanK6.TraceBounds LeanK6.TracePairing LeanK6.LocalBridge
open scoped Kronecker TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000
set_option maxRecDepth 4500

variable {K : Type} [Field K] {n : ℕ} {d m : Fin n → ℕ}

section General

variable {V : Type} [Fintype V] [DecidableEq V] (A : Action (matrixTable d) K V)
local notation "S" => arrows A A
variable {I : Type} [Fintype I] (u : Basis I K (arrows A A)) (v : I → arrows A A)

def duality : Prop := ∀ f : S, ∀ i, u.repr f i = Matrix.trace (f.val * (v i).val)

theorem sum_traces (h : duality A u v) (f g : S) :
    (∑ i, Matrix.trace (f.val * (u i).val) * Matrix.trace (g.val * (v i).val)) =
      Matrix.trace (f.val * g.val) := by
  simp_rw [← h g,mul_comm (Matrix.trace _)]
  let l := (Matrix.traceLinearMap V K K).comp
    ((LinearMap.mulLeft K f.val).comp (arrows A A).subtype)
  have e := congrArg l (u.sum_repr g)
  rw [map_sum] at e
  simp only [map_smul,smul_eq_mul] at e
  exact e

theorem casimir_from_pairing [CharZero K] (h : duality A u v)
    {T : Matrix (V × V) (V × V) K} {N : K}
    (hT : T ∈ productEnd A)
    (tr : ∀ f g : S, Matrix.trace ((f.val ⊗ₖ g.val) * T) = N * Matrix.trace (f.val * g.val)) :
    T = N • ∑ i, (u i).val ⊗ₖ (v i).val := by
  let R := N • ∑ i, external A (u i ⊗ₜ[K] v i)
  have hr : R.val = N • ∑ i, (u i).val ⊗ₖ (v i).val := by
    change (productEnd A).subtype (N • ∑ i, external A (u i ⊗ₜ[K] v i)) = _
    rw [map_smul,map_sum]
    exact congrArg (N • ·) (Finset.sum_congr rfl fun _ _ => external_apply _ _ _)
  rw [← hr]
  refine congrArg (fun z : productEnd A => z.val) (show ⟨T,hT⟩ = R from ?_)
  apply ext_by_traces
  intro f g
  rw [hr,tr f g,← sum_traces A u v h f g]
  simp only [Matrix.mul_smul,Matrix.mul_sum,Matrix.trace_smul,Matrix.trace_sum,
    ← Matrix.mul_kronecker_mul,Matrix.trace_kronecker,smul_eq_mul]

end General

section Application

variable {I : Type} [Fintype I] [CharZero K]
    (hd : ∀ i, NeZero (d i)) {x : Slot (BlockIx d) → K}

local notation "A₀" => actionOnBlocks K d m
local notation "S" => arrows (actionOnBlocks K d m) (actionOnBlocks K d m)
local notation "T" => bent (TraceBounds.diagonal m x)

def TraceIdentity (m : Fin n → ℕ) (x : Slot (BlockIx d) → K) : Prop :=
  ∀ f g : arrows (actionOnBlocks K d m) (actionOnBlocks K d m),
    Matrix.trace ((f.val ⊗ₖ g.val) * bent (TraceBounds.diagonal m x)) =
      (((∑ i, d i ^ 2 : ℕ) : K)) * Matrix.trace (f.val * g.val)

omit [CharZero K] [Fintype I] in
theorem trace_identity {H E : Type} [Ring H] [HopfAlgebra K H] [Ring E] [HopfAlgebra K E]
    [∀ i, NeZero (d i)] (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
    (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (be : Basis (BlockIx d × BlockIx d) K E)
    (hbe : Fits be (External.times (matrixTable d) (matrixTable d)))
    (he : read be = External.grid (read b) (External.cop (read b)))
    (hse : Function.Involutive (HopfAlgebra.antipode K (A := E))) :
    TraceIdentity m (read b) := by
  intro f g
  let F := DiagonalAction.morphism b hb A₀ A₀ f.val f.property
  let G := DiagonalAction.morphism b hb A₀ A₀ g.val g.property
  rw [← DiagonalAction.standard_trace b hb hs be hbe he hse]
  exact DiagonalAction.bent_trace_identity b hb hs be hbe he hse F G

section
open LeanK6.TraceBounds.External
open LeanK6.Power.Half.Double

include hd in
omit [Fintype I] in
theorem TraceIdentity.of_valid (hx : Valid (matrixTable d) x) : TraceIdentity m x := by
  let := hd
  let e : SplitAlg K d ≃ₐ[K] SplitAlg K d := AlgEquiv.refl
  let b := splitBasis e
  have hb := split_fits e
  let := hopfOfTable b (matrixTable d) x hb hx
  have h : read b = x := read_rebuild b hb x hx
  have hs : Function.Involutive (HopfAlgebra.antipode K (A := SplitAlg K d)) := by
    apply Diagonal.involutive_of_table b
    change Diagonal.InvolutiveTable (read b)
    rw [h]
    exact AntipodeTrace.involutive_table_charZero hd x hx
  let be := b.tensorProduct b
  let hbe := times_fits b b hb hb
  let := hopfOfTable be (times (matrixTable d) (matrixTable d)) (grid (read b) (cop (read b)))
    hbe (grid_valid (read_valid b hb) (cop_valid b hb hs))
  obtain ⟨he,hse⟩ := exists_exterior b hb hs
  rw [← h]
  exact trace_identity b hb hs be hbe he hse

end

theorem end_trace_dual_formula (tr : TraceIdentity m x)
    (hT : CommutesWithUnits (D := SimpleCoord d) (M := SimpleCoord m) T)
    {u : Basis I K S} {v : I → S} (h : duality A₀ u v) :
    T = (((∑ i, d i ^ 2 : ℕ) : K)) • ∑ i, (u i).val ⊗ₖ (v i).val :=
  casimir_from_pairing A₀ u v h ((commutes_iff _).mp hT) tr

omit [CharZero K] [Fintype I] in
theorem duality_of_blocks {u : Basis I K (Blocks (SimpleCoord m) K)}
    {v : I → Blocks (SimpleCoord m) K} (h : TraceDual (fun i => (d i : K)) u v) :
    duality A₀ (u.map (blockEquiv hd K m)) (fun i => blockEquiv hd K m (v i)) := by
  intro f i
  obtain ⟨f,rfl⟩ := (blockEquiv hd K m).surjective f
  rw [Basis.map_repr,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
      blockEquiv_apply,blockEquiv_apply,trace_amplify_mul]
  simpa only [SimpleCoord,Fintype.card_fin] using h f i

end Application

end LeanK6.Divisibility.EndComparison
end
