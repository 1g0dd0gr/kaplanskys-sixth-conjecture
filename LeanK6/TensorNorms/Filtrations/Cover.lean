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

public import LeanK6.TensorNorms.Filtrations.Form
public import LeanK6.Algebra.Double.Faithful

@[expose] public section

noncomputable section
namespace LeanK6.Flag.TensorSlots.Cross
open LeanK6.Power.Half Matrix Module
open scoped TensorProduct Kronecker
variable {K : Type} [Field K] {ι : Type} [Fintype ι]
    {t : LeanK6.GroundField.Table ι} {x : LeanK6.GroundField.Slot ι → K}
    {s : ι → ι → K}
    {Z V W : Type} [Fintype Z] [Fintype V] [Fintype W]
    [DecidableEq Z] [DecidableEq V] [DecidableEq W]

def coord (K Z V : Type) [Field K] [Fintype Z] [Fintype V] [DecidableEq Z] [DecidableEq V] :
    (Z → K) ⊗[K] (V → K) ≃ₗ[K] ((Z × V) → K) :=
  ((Pi.basisFun K Z).tensorProduct (Pi.basisFun K V)).equivFun

theorem coord_tmul (v : Z → K) (w : V → K) (z : Z) (i : V) :
    coord K Z V (v ⊗ₜ[K] w) (z,i) = v z * w i := by
  simp only [coord,Basis.equivFun_apply,Basis.tensorProduct_repr_tmul_apply,
    Pi.basisFun_repr,smul_eq_mul,mul_comm]

end LeanK6.Flag.TensorSlots.Cross

end

/-!
# A single regular cover for all the initial norms of §6.2

Use the action and coaction on H ⊗ H, with the antipode acting on the right factor.
Contraction of the right leg by the counit gives a map onto the regular module.
Consequently evaluation on 1 ⊗ 1 retracts each column map. Naturality holds for all
H-linear maps. Applying that naturality to a tensor of two columns supplies the single
fixed morphism for the lower tensor estimate, with no choices depending on the two
words.
-/
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 140000
namespace LeanK6.Flag.TensorSlots.Regular
open LeanK6.Power.Half LeanK6.GroundField Matrix Module
open scoped TensorProduct Kronecker

attribute [local implicit_reducible] Double.Letter.tensor Double.Faithful.letter

variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {x : LeanK6.GroundField.Slot ι → K}
    (b : Basis ι K H) (hb : Fits b t)
    {U V W Y : Double.Letter.{0} t x}

/-- H-linear maps in coordinates without a coaction condition. -/
abbrev arrows (U V : Double.Letter.{0} t x) := LeanK6.Power.Half.arrows U.R V.R

def comp (f : arrows V W) (g : arrows U V) : arrows U W :=
  ⟨f.val * g.val,fun i => by
    rw [Matrix.mul_assoc,g.property i,← Matrix.mul_assoc,f.property i,Matrix.mul_assoc]⟩

def one (U : Double.Letter.{0} t x) : arrows U U :=
  ⟨1,fun _ => by rw [Matrix.one_mul,Matrix.mul_one]⟩

def tensor (hx : Valid t x) (f : arrows U V) (g : arrows W Y) :
    arrows (Double.Letter.tensor b hb hx U W) (Double.Letter.tensor b hb hx V Y) := by
  exact ⟨f.val ⊗ₖ g.val,LeanK6.Power.Half.arrows.tensor hx f.property g.property⟩

theorem kronecker_vector {P Q R S : Type} [Fintype P] [Fintype Q] [Fintype R] [Fintype S]
    [DecidableEq P] [DecidableEq Q] [DecidableEq R] [DecidableEq S]
    (f : Matrix R P K) (g : Matrix S Q K) (a : P → K) (d : Q → K) :
    (f ⊗ₖ g) *ᵥ (Cross.coord K P Q (a ⊗ₜ[K] d)) =
      Cross.coord K R S ((f *ᵥ a) ⊗ₜ[K] (g *ᵥ d)) := by
  ext ⟨i,j⟩
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kronecker_apply,
    Cross.coord_tmul,Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

namespace Cover
open Double.Faithful

/-- The fixed vector mapping to the algebra unit under id ⊗ ε. -/
def point (t : Table ι) (K : Type) [Field K] : ι × ι → K :=
  fun p => (t.unitCoeff p.1 : K) * (t.unitCoeff p.2 : K)

/-- The regular projection (id ⊗ ε). -/
def onto : Matrix ι (ι × ι) K :=
  Matrix.of fun j p => (if j = p.1 then 1 else 0) * counit (read b) p.2

theorem project (v : ι × ι → K) (i : ι) :
    (onto b *ᵥ v) i = ∑ j, counit (read b) j * v (i,j) := by
  simp [Matrix.mulVec,dotProduct,onto,Fintype.sum_prod_type,ite_mul]

include hb in
theorem point_unit : onto b *ᵥ point t K = fun j => (t.unitCoeff j : K) := by
  have h := (read_valid b hb).2.2.1
  ext j
  rw [project]
  simp only [point]
  conv_lhs => enter [2,i]; rw [mul_left_comm, mul_comm (counit (read b) i)]
  rw [← Finset.mul_sum,h,mul_one]

theorem onto_good : State.good (letter b hb).R (L b hb) (onto b) := by
  intro h
  ext i ⟨k,l⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.mul_apply]
  simp only [onto,Matrix.of_apply,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,
    Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  simp only [letter,Action.tensor,combine_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.kronecker_apply,Finset.mul_sum]
  have step (a d : ι) : (∑ j, counit (read b) j * (comul (read b) h a d *
      ((L b hb).mat a i k * (D b hb).mat d j l))) =
      (comul (read b) h a d * counit (read b) d) * ((L b hb).mat a i k * counit (read b) l) := by
    conv_lhs => enter [2,j]; rw [mul_comm, mul_assoc, mul_assoc]
    rw [← Finset.mul_sum,← Finset.mul_sum,D_counit]
    ring
  rw [Finset.sum_comm]
  conv_lhs => enter [2,a]; rw [Finset.sum_comm]
  simp only [step,← Finset.sum_mul,(read_valid b hb).2.2.2.2.2.2.1,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

variable (R : Double.Letter.{0} t (read b))

def orbit : (R.V → K) →ₗ[K] Matrix R.V ι K where
  toFun v := Matrix.of fun i j => (R.R.mat j *ᵥ v) i
  map_add' u v := by ext; simp only [Matrix.of_apply,Matrix.add_apply,Matrix.mulVec_add,Pi.add_apply]
  map_smul' c u := by ext; simp only [Matrix.of_apply,Matrix.smul_apply,Matrix.mulVec_smul,
    Pi.smul_apply,RingHom.id_apply]

theorem orbit_good (v : R.V → K) : State.good (L b hb) R.R (orbit b R v) := by
  intro i
  ext a j
  have hh := congrFun (congrArg (fun M => M *ᵥ v) (R.R.mul i j)) a
  simp only [Matrix.sum_mulVec,Matrix.smul_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    ← Matrix.mulVec_mulVec] at hh
  change _ = (R.R.mat i *ᵥ (R.R.mat j *ᵥ v)) a
  rw [hh,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp only [L,action,LinearMap.toMatrix_apply]
  change (R.R.mat k *ᵥ v) a * b.coord k (b i * b j) = _
  rw [hb.2,mul_comm]

def column : (R.V → K) →ₗ[K] arrows (letter b hb) R where
  toFun v := ⟨orbit b R v * onto b,fun i => by
    rw [Matrix.mul_assoc,onto_good b hb i,← Matrix.mul_assoc,orbit_good b hb R v i,
      Matrix.mul_assoc]⟩
  map_add' u v := by
    apply Subtype.ext
    exact (congrArg (· * onto b) (map_add (orbit b R) u v)).trans (Matrix.add_mul _ _ _)
  map_smul' c u := by
    apply Subtype.ext
    exact (congrArg (· * onto b) (map_smul (orbit b R) c u)).trans (Matrix.smul_mul _ _ _)

theorem retract (v : R.V → K) : (column b hb R v).val *ᵥ point t K = v := by
  change (orbit b R v * onto b) *ᵥ point t K = _
  rw [← Matrix.mulVec_mulVec,point_unit b hb]
  have h := congrArg (fun M => M *ᵥ v) R.R.unit
  simp only [Matrix.sum_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] at h
  refine Eq.trans ?_ h
  ext i
  rw [Matrix.mulVec,dotProduct]
  simp only [orbit,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,mul_comm]

theorem injective : Function.Injective (column b hb R) := by
  intro u v h
  exact (retract b hb R u).symm.trans ((congrArg (fun f => f.val *ᵥ point t K) h).trans
    (retract b hb R v))

variable {R} {S : Double.Letter.{0} t (read b)}

theorem natural (f : arrows R S) (v : R.V → K) :
    comp f (column b hb R v) = column b hb S (f.val *ᵥ v) := by
  apply Subtype.ext
  change f.val * (orbit b R v * onto b) = orbit b S (f.val *ᵥ v) * onto b
  rw [← Matrix.mul_assoc]
  suffices f.val * orbit b R v = orbit b S (f.val *ᵥ v) by rw [this]
  ext i j
  change (f.val *ᵥ (R.R.mat j *ᵥ v)) i = (S.R.mat j *ᵥ f.val *ᵥ v) i
  rw [Matrix.mulVec_mulVec,f.property j,Matrix.mulVec_mulVec]

local notation "G" => letter b hb
local notation "prod" => Double.Letter.tensor b hb (read_valid b hb)

def diagonal : arrows G (prod G G) :=
  column b hb (prod G G) (Cross.coord K _ _ (point t K ⊗ₜ[K] point t K))

theorem diagonal_column (v : R.V → K) (z : S.V → K) :
    comp (tensor b hb (read_valid b hb) (column b hb R v) (column b hb S z))
      (diagonal b hb) =
      column b hb (prod R S) (Cross.coord K _ _ (v ⊗ₜ[K] z)) := by
  rw [diagonal,natural]
  exact congrArg (column b hb (prod R S)) (by
    have h := kronecker_vector (column b hb R v).val (column b hb S z).val (point t K) (point t K)
    rw [retract,retract] at h
    exact h)

end Cover
end LeanK6.Flag.TensorSlots.Regular

end
