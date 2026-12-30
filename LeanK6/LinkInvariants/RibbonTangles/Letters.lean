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

public import LeanK6.LinkInvariants.RibbonTangles.Finite
public import LeanK6.LinkInvariants.RibbonTangles.BraidClosure.Cross
public import LeanK6.Algebra.Double.DoubleCoalgebra

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The double on Yetter–Drinfeld words and their morphisms (§5.2)
-/

noncomputable section
namespace LeanK6.Ribbon
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian
open Module Matrix
open scoped Kronecker TensorProduct

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5200

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {d : Fin n → ℕ} {ρ : J ≃ₐ[K] SplitAlg K d}
    {T : Crossing K J} {hs : Function.Involutive (HopfAlgebra.antipode K (A := J))}



open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.Flag.TensorSlots
open LeanK6.TraceBounds

variable {H ι : Type} [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {x : Slot ι → K} {b : Basis ι K H}

attribute [local implicit_reducible] Letter.tensor Letter.empty State.contra State.sumWord


/-- The represented double with its two families of generators. The matrix identities hold
for isomorphic Hopf algebra realizations of the double. -/
structure Realization (t : Table ι) (x : Slot ι → K) (J : Type)
    [Ring J] [HopfAlgebra K J] where
  δ : Presented t x ≃ₐ[K] J
  T : Crossing K J
  invol : Function.Involutive (HopfAlgebra.antipode K (A := J))
  Rleg : Leg.Model (baseLeg t x) (Bialgebra.comulAlgHom K J) (Bialgebra.counitAlgHom K J)
    (HopfAlgebra.antipode K) (fun i => δ (genR t x i))
  Aleg : Leg.Model (dualLeg t x) (Bialgebra.comulAlgHom K J) (Bialgebra.counitAlgHom K J)
    (HopfAlgebra.antipode K) (fun i => δ (genA t x i))
  raw : T.raw = ∑ i, δ (genA t x i) ⊗ₜ[K] δ (genR t x i)

namespace Realization

section Generators
variable (r : Realization t x J) (U V : Letter.{0} t x)

def act : J →ₐ[K] Matrix U.V U.V K :=
  (Pair.asPair U.R U.A U.compatible).lift.comp r.δ.symm.toAlgHom

omit [DecidableEq ι] in
theorem act_R (i : ι) : r.act U (r.δ (genR t x i)) = U.R.mat i := by
  change (Pair.asPair U.R U.A U.compatible).lift (r.δ.symm (r.δ (genR t x i))) = _
  rw [AlgEquiv.symm_apply_apply]
  exact Pair.liftR _ i

omit [DecidableEq ι] in
theorem act_A (i : ι) : r.act U (r.δ (genA t x i)) = U.A.mat i := by
  change (Pair.asPair U.R U.A U.compatible).lift (r.δ.symm (r.δ (genA t x i))) = _
  rw [AlgEquiv.symm_apply_apply]
  exact Pair.liftA _ i

omit [DecidableEq ι] in
theorem eq_of_gen {B : Type} [Ring B] [Algebra K B] {P Q : J →ₐ[K] B}
    (hR : ∀ i, P (r.δ (genR t x i)) = Q (r.δ (genR t x i)))
    (hA : ∀ i, P (r.δ (genA t x i)) = Q (r.δ (genA t x i))) : P = Q := by
  have e : P.comp r.δ.toAlgHom = Q.comp r.δ.toAlgHom := Double.hom_eq hR hA
  apply AlgHom.ext
  intro z
  obtain ⟨a,rfl⟩ := r.δ.surjective z
  exact DFunLike.congr_fun e a

theorem maps : Maps U V = Rep.Maps (r.act U) (r.act V) := by
  ext f
  constructor
  · intro hf z
    obtain ⟨a,rfl⟩ := r.δ.surjective z
    refine Double.induction (p := fun u => r.act V (r.δ u) * f = f * r.act U (r.δ u))
      ?_ ?_ ?_ ?_ ?_ a
    · intro c
      rw [AlgEquiv.commutes,AlgHom.commutes,AlgHom.commutes,
        Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
        Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
    · intro i
      rw [act_R,act_R]
      exact (hf.1 i).symm
    · intro i
      rw [act_A,act_A]
      exact (hf.2 i).symm
    · intro u v hu hv
      rw [map_mul,map_mul,map_mul,Matrix.mul_assoc,hv,← Matrix.mul_assoc,hu,Matrix.mul_assoc]
    · intro u v hu hv
      rw [map_add,map_add,map_add,Matrix.add_mul,Matrix.mul_add,hu,hv]
  · intro hf
    refine ⟨fun i => ?_,fun i => ?_⟩
    · simpa only [act_R] using (hf (r.δ (genR t x i))).symm
    · simpa only [act_A] using (hf (r.δ (genA t x i))).symm

theorem act_sum {m : ℕ} (W : Fin m → Letter.{0} t x) :
    r.act (State.sumWord W) = Rep.direct (fun i => r.act (W i)) := by
  apply r.eq_of_gen
  · intro i
    rw [act_R]
    refine Eq.trans ?_ (Rep.direct_apply (fun j => r.act (W j)) (r.δ (genR t x i))).symm
    simp only [act_R]
    rfl
  · intro i
    rw [act_A]
    refine Eq.trans ?_ (Rep.direct_apply (fun j => r.act (W j)) (r.δ (genA t x i))).symm
    simp only [act_A]
    rfl

theorem crossing : Rep.crossing (r.act U) (r.act V) r.T = cross U.A V.R := by
  ext i j
  rw [Rep.crossing,Rep.shift_mul,r.raw]
  simp only [map_sum,Rep.external_apply,act_R,act_A,Matrix.sum_apply,
    cross,Matrix.of_apply]
  rfl

end Generators

variable (r : Realization t (read b) J) (hb : Fits b t) (U V : Letter.{0} t (read b))

theorem act_empty :
    r.act (Letter.empty b hb (read_valid b hb)) = Rep.unit K J := by
  apply r.eq_of_gen
  · intro i
    rw [act_R]
    refine Eq.trans ?_ (Rep.unit_apply (K := K) (r.δ (genR t (read b) i))).symm
    exact congrArg (fun c : K => c • (1 : Matrix Unit Unit K)) (r.Rleg.eps i).symm
  · intro i
    rw [act_A]
    refine Eq.trans ?_ (Rep.unit_apply (K := K) (r.δ (genA t (read b) i))).symm
    exact congrArg (fun c : K => c • (1 : Matrix Unit Unit K)) (r.Aleg.eps i).symm

theorem act_tensor : r.act (Letter.tensor b hb (read_valid b hb) U V) =
    Rep.pair (r.act U) (r.act V) := by
  apply r.eq_of_gen
  · intro i
    rw [act_R]
    refine Eq.trans ?_ (Rep.pair_eq (r.act U) (r.act V) (r.δ (genR t (read b) i))).symm
    have h : Coalgebra.comul (R := K) (r.δ (genR t (read b) i)) =
        ∑ j, ∑ k, comul (read b) i j k •
          (r.δ (genR t (read b) j) ⊗ₜ[K] r.δ (genR t (read b) k)) := r.Rleg.delta i
    simp only [h,map_sum,map_smul,Rep.external_apply,act_R]
    rfl
  · intro i
    rw [act_A]
    refine Eq.trans ?_ (Rep.pair_eq (r.act U) (r.act V) (r.δ (genA t (read b) i))).symm
    have h : Coalgebra.comul (R := K) (r.δ (genA t (read b) i)) =
        ∑ j, ∑ k, (t.mulCoeff j k i : K) •
          (r.δ (genA t (read b) j) ⊗ₜ[K] r.δ (genA t (read b) k)) := r.Aleg.delta i
    simp only [h,map_sum,map_smul,Rep.external_apply,act_A]
    rfl

theorem act_contra (s : Function.Involutive (HopfAlgebra.antipode K (A := H))) :
    r.act (State.contra b hb s U) = Rep.dual (r.act U) := by
  apply r.eq_of_gen
  · intro i
    rw [act_R]
    refine Eq.trans ?_ (Rep.dual_apply (r.act U) (r.δ (genR t (read b) i))).symm
    rw [r.Rleg.anti]
    simp only [map_sum,map_smul,act_R]
    exact Center.dual_entry b hb U.R i
  · intro i
    rw [act_A]
    refine Eq.trans ?_ (Rep.dual_apply (r.act U) (r.δ (genA t (read b) i))).symm
    rw [r.Aleg.anti]
    simp only [map_sum,map_smul,act_A]
    rfl

include hb in
theorem reverse_crossing (s : Function.Involutive (HopfAlgebra.antipode K (A := H))) :
    Rep.crossing (r.act V) (r.act U) (r.T.reverse r.invol) =
      inverseCross U.A V.R (antipode (read b)) := by
  have h := Rep.cross_inverse r.T (r.act U) (r.act V) r.invol
  rw [r.crossing] at h
  have e := congrArg (fun a => a * inverseCross U.A V.R (antipode (read b))) h
  rw [Matrix.mul_assoc,inverse_right U.A V.R (read_reverse b hb s),
    Matrix.mul_one,Matrix.one_mul] at e
  exact e

end Realization
end LeanK6.Ribbon
