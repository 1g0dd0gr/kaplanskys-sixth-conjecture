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

public import LeanK6.TensorNorms.FusionNorms.Form
public import LeanK6.TensorNorms.Filtrations.Pairing
public import LeanK6.Divisibility.TensorProducts.PBW

@[expose] public section

/-!
# The regular module as a quotient of a fixed word G

Dominance of F gives an epimorphism onto the regular module.
-/
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500
namespace LeanK6.Flag.TensorSlots.Regular.FusCover
open LeanK6.Power.Half LeanK6.GroundField Matrix Module
open LeanK6.Power.Half.Double.Fus (Dominant Labels)
open LeanK6.Power.Half.Double.Faithful (L)
open LeanK6.Flag.TensorSlots.Regular.Cover (orbit orbit_good)
open scoped TensorProduct Kronecker

attribute [local implicit_reducible] Double.Letter.tensor

variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H]
    [Fintype ι] [DecidableEq ι] {t : Table ι}
    (b : Basis ι K H) (hb : Fits b t) {Sm : Type}
    (Λ : Labels Sm (Double.Letter.{0} t (read b))) [Dominant b hb Λ]

def point : (Dominant.word b hb Λ).V → K := Dominant.point (b := b) (hb := hb) (Λ := Λ)

def onto : Matrix ι (Dominant.word b hb Λ).V K := Dominant.onto (b := b) (hb := hb) (Λ := Λ)

theorem point_unit : onto b hb Λ *ᵥ point b hb Λ = fun j => (t.unitCoeff j : K) :=
  Dominant.point_unit

theorem onto_good : State.good (Dominant.word b hb Λ).R (L b hb) (onto b hb Λ) :=
  Dominant.onto_good

/-- Every simple object of C occurs in G: no matrix unit acts on G as zero. -/
theorem ne_zero (i : ι) : (Dominant.word b hb Λ).R.mat i ≠ 0 := by
  intro h
  have e := onto_good b hb Λ i
  rw [h,Matrix.mul_zero] at e
  have z := congrArg (fun M => M *ᵥ point b hb Λ) e
  simp only [Matrix.zero_mulVec,← Matrix.mulVec_mulVec,point_unit] at z
  have g : (L b hb).mat i *ᵥ (fun j => (t.unitCoeff j : K)) = Pi.single i 1 := by
    funext a
    have := Double.Faithful.unit_right b hb a i
    simpa [Matrix.mulVec,dotProduct,mul_comm,Pi.single_apply,eq_comm] using this
  rw [g] at z
  exact one_ne_zero ((Pi.single_eq_same (M := fun _ => K) i 1).symm.trans (congrFun z i).symm)

variable (R : Double.Letter.{0} t (read b))

def column : (R.V → K) →ₗ[K] arrows (Dominant.word b hb Λ) R where
  toFun v := ⟨orbit b R v * onto b hb Λ,fun i => by
    rw [Matrix.mul_assoc,onto_good b hb Λ i,← Matrix.mul_assoc,orbit_good b hb R v i,
      Matrix.mul_assoc]⟩
  map_add' u v := by
    apply Subtype.ext
    exact (congrArg (· * onto b hb Λ) (map_add (orbit b R) u v)).trans (Matrix.add_mul _ _ _)
  map_smul' c u := by
    apply Subtype.ext
    exact (congrArg (· * onto b hb Λ) (map_smul (orbit b R) c u)).trans (Matrix.smul_mul _ _ _)

theorem retract (v : R.V → K) : (column b hb Λ R v).val *ᵥ point b hb Λ = v := by
  change (orbit b R v * onto b hb Λ) *ᵥ point b hb Λ = _
  rw [← Matrix.mulVec_mulVec,point_unit b hb Λ]
  have h := congrArg (fun M => M *ᵥ v) R.R.unit
  simp only [Matrix.sum_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] at h
  refine Eq.trans ?_ h
  ext i
  rw [Matrix.mulVec,dotProduct]
  simp only [orbit,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,mul_comm]

theorem injective : Function.Injective (column b hb Λ R) := by
  intro u v h
  exact (retract b hb Λ R u).symm.trans ((congrArg (fun f => f.val *ᵥ point b hb Λ) h).trans
    (retract b hb Λ R v))

variable {R} {S : Double.Letter.{0} t (read b)}

theorem natural (f : arrows R S) (v : R.V → K) :
    comp f (column b hb Λ R v) = column b hb Λ S (f.val *ᵥ v) := by
  apply Subtype.ext
  change f.val * (orbit b R v * onto b hb Λ) = orbit b S (f.val *ᵥ v) * onto b hb Λ
  rw [← Matrix.mul_assoc]
  suffices f.val * orbit b R v = orbit b S (f.val *ᵥ v) by rw [this]
  ext i j
  change (f.val *ᵥ (R.R.mat j *ᵥ v)) i = (S.R.mat j *ᵥ f.val *ᵥ v) i
  rw [Matrix.mulVec_mulVec,f.property j,Matrix.mulVec_mulVec]

local notation "G" => Dominant.word b hb Λ
local notation "prod" => Double.Letter.tensor b hb (read_valid b hb)

def splitting : Matrix (G).V ι K := orbit b G (point b hb Λ)

theorem splitting_good : State.good (L b hb) (G).R (splitting b hb Λ) :=
  orbit_good b hb G (point b hb Λ)

theorem onto_orbit (z : (G).V → K) :
    onto b hb Λ * orbit b G z = LinearMap.toMatrix b b
      (LinearMap.mulRight K (b.equivFun.symm (onto b hb Λ *ᵥ z))) := by
  let x := b.equivFun.symm (onto b hb Λ *ᵥ z)
  have hx : (fun j => b.repr x j) = onto b hb Λ *ᵥ z :=
    b.equivFun.apply_symm_apply _
  ext i j
  change (onto b hb Λ *ᵥ ((G).R.mat j *ᵥ z)) i = _
  rw [Matrix.mulVec_mulVec,onto_good,← Matrix.mulVec_mulVec]
  conv_lhs => rw [← hx]
  rw [LinearMap.toMatrix_apply]
  exact congrFun (LinearMap.toMatrix_mulVec_repr b b (Algebra.lmul K H (b j)) x) i

theorem split : onto b hb Λ * splitting b hb Λ = 1 := by
  have e : b.equivFun.symm (onto b hb Λ *ᵥ point b hb Λ) = 1 := by
    apply b.equivFun.injective
    rw [b.equivFun.apply_symm_apply,point_unit]
    exact funext fun i => (hb.1 i).symm
  rw [splitting,onto_orbit,e,show LinearMap.mulRight K (1 : H) = LinearMap.id from
    LinearMap.ext fun _ => mul_one _,LinearMap.toMatrix_id]

def delta : Matrix (ι × ι) ι K :=
  LinearMap.toMatrix b (b.tensorProduct b) (Coalgebra.comul (R := K) (A := H))

theorem column_split (v : R.V → K) :
    (column b hb Λ R v).val * splitting b hb Λ = orbit b R v := by
  change orbit b R v * onto b hb Λ * splitting b hb Λ = _
  rw [Matrix.mul_assoc,split,Matrix.mul_one]

theorem tensor_orbit (v : R.V → K) (z : S.V → K) :
    (orbit b R v ⊗ₖ orbit b S z) * delta b =
      orbit b (prod R S) (Cross.coord K _ _ (v ⊗ₜ[K] z)) := by
  ext ⟨r,s⟩ h
  change _ = (combine R.R.mat S.R.mat (comul (read b) h) *ᵥ
    Cross.coord K _ _ (v ⊗ₜ[K] z)) (r,s)
  rw [Matrix.mul_apply,Fintype.sum_prod_type,combine_apply]
  simp only [Matrix.sum_mulVec,Matrix.smul_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [kronecker_vector,Cross.coord_tmul,Matrix.kronecker_apply,mul_comm]
  simp only [delta,LinearMap.toMatrix_apply,comul,LeanK6.Power.Half.read,coordinates,Basis.coord_apply]
  rfl

def diagonal : arrows G (prod G G) :=
  ⟨((splitting b hb Λ) ⊗ₖ (splitting b hb Λ)) * delta b * onto b hb Λ, by
    rw [splitting,tensor_orbit b hb]
    exact (column b hb Λ (prod G G)
      (Cross.coord K _ _ (point b hb Λ ⊗ₜ[K] point b hb Λ))).property⟩

theorem diagonal_column (v : R.V → K) (z : S.V → K) :
    comp (tensor b hb (read_valid b hb) (column b hb Λ R v) (column b hb Λ S z))
      (diagonal b hb Λ) =
      column b hb Λ (prod R S) (Cross.coord K _ _ (v ⊗ₜ[K] z)) := by
  apply Subtype.ext
  change ((column b hb Λ R v).val ⊗ₖ (column b hb Λ S z).val) *
      ((splitting b hb Λ ⊗ₖ splitting b hb Λ) * delta b * onto b hb Λ) =
    orbit b (prod R S) (Cross.coord K _ _ (v ⊗ₜ[K] z)) * onto b hb Λ
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,
    column_split,column_split,tensor_orbit b hb]

variable (E : Pairings t (read b))

def regularTrace (K H : Type) [Field K] [Ring H] [Algebra K H] : Dual K H :=
  (LinearMap.trace K H).comp (LinearMap.mul K H).flip

theorem regularTrace_apply (z : H) :
    regularTrace K H z = LinearMap.trace K H (LinearMap.mulRight K z) := rfl

def lambda : Dual K ((G).V → K) :=
  (regularTrace K H).comp (b.equivFun.symm.toLinearMap.comp (onto b hb Λ).mulVecLin)

theorem lambda_column (z : (G).V → K) :
    lambda b hb Λ z = Matrix.trace (column b hb Λ G z).val := by
  change regularTrace K H (b.equivFun.symm (onto b hb Λ *ᵥ z)) =
    Matrix.trace (orbit b G z * onto b hb Λ)
  rw [regularTrace_apply,LinearMap.trace_eq_matrix_trace K b,Matrix.trace_mul_comm,
    onto_orbit]

def evaluate (V : Double.Letter.{0} t (read b)) :
    arrows G V →ₗ[K] (V.V → K) where
  toFun f := f.val *ᵥ point b hb Λ
  map_add' _ _ := Matrix.add_mulVec _ _ _
  map_smul' _ _ := Matrix.smul_mulVec _ _ _

theorem evaluate_column (V : Double.Letter.{0} t (read b)) (v : V.V → K) :
    evaluate b hb Λ V (column b hb Λ V v) = v := retract b hb Λ V v

def testFunctional : Dual K (arrows G (prod G G)) :=
  (TensorProduct.dualDistrib K _ _ (lambda b hb Λ ⊗ₜ[K] lambda b hb Λ)).comp
    ((Cross.coord K (G).V (G).V).symm.toLinearMap.comp (evaluate b hb Λ (prod G G)))

def contraction : arrows (prod G G) G :=
  (E.e G (prod G G)).symm (testFunctional b hb Λ)

theorem represented (a c : (G).V → K) :
    Matrix.trace ((contraction b hb Λ E).val *
      (column b hb Λ (prod G G) (Cross.coord K (G).V (G).V (a ⊗ₜ[K] c))).val) =
      lambda b hb Λ a * lambda b hb Λ c := by
  rw [← E.trace G (prod G G),contraction,LinearEquiv.apply_symm_apply]
  let z := Cross.coord K (G).V (G).V (a ⊗ₜ[K] c)
  let L := TensorProduct.dualDistrib K ((G).V → K) ((G).V → K) (lambda b hb Λ ⊗ₜ[K] lambda b hb Λ)
  let e := (Cross.coord K (G).V (G).V).symm
  refine (congrArg (fun y => L (e y)) (evaluate_column b hb Λ (prod G G) z)).trans ?_
  change L ((Cross.coord K (G).V (G).V).symm ((Cross.coord K (G).V (G).V) _)) = _
  rw [LinearEquiv.symm_apply_apply]
  exact TensorProduct.dualDistrib_apply _ _ _ _

theorem lambda_row (f : arrows R G) (v : R.V → K) :
    lambda b hb Λ (f.val *ᵥ v) = E.e G R f (column b hb Λ R v) := by
  rw [E.trace,lambda_column,← natural]
  rfl

def rows (f : arrows R G) (g : arrows S G) : arrows (prod R S) G :=
  comp (contraction b hb Λ E) (tensor b hb (read_valid b hb) f g)

theorem identity_pure (f : arrows R G) (g : arrows S G) (v : R.V → K) (z : S.V → K) :
    E.e G (prod R S) (rows b hb Λ E f g) (column b hb Λ (prod R S)
      (Cross.coord K R.V S.V (v ⊗ₜ[K] z))) =
      E.e G R f (column b hb Λ R v) * E.e G S g (column b hb Λ S z) := by
  rw [E.trace,← lambda_row,← lambda_row]
  let F := tensor b hb (read_valid b hb) f g
  let w := Cross.coord K R.V S.V (v ⊗ₜ[K] z)
  change Matrix.trace ((contraction b hb Λ E).val * F.val * (column b hb Λ (prod R S) w).val) = _
  rw [Matrix.mul_assoc]
  change Matrix.trace ((contraction b hb Λ E).val * (comp F (column b hb Λ (prod R S) w)).val) = _
  rw [natural]
  have he : F.val *ᵥ w = Cross.coord K _ _ ((f.val *ᵥ v) ⊗ₜ[K] (g.val *ᵥ z)) :=
    kronecker_vector f.val g.val v z
  rw [he,represented]

theorem identity (f : arrows R G) (g : arrows S G)
    (w : (R.V → K) ⊗[K] (S.V → K)) :
    E.e G (prod R S) (rows b hb Λ E f g) (column b hb Λ (prod R S) (Cross.coord K _ _ w)) =
      TensorProduct.dualDistrib K (R.V → K) (S.V → K)
        (LeanK6.Orthogonal.row (E.e G R) (column b hb Λ R) f ⊗ₜ[K]
         LeanK6.Orthogonal.row (E.e G S) (column b hb Λ S) g) w := by
  induction w using TensorProduct.inductionOn with
  | add _ _ ih jh => rw [map_add,map_add,map_add,map_add,ih,jh]
  | tmul v z => rw [identity_pure,TensorProduct.dualDistrib_apply]; rfl

end LeanK6.Flag.TensorSlots.Regular.FusCover
