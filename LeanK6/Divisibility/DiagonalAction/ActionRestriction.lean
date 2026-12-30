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
public import LeanK6.TensorNorms.FusionNorms.Half
public import LeanK6.Divisibility.ProductActions.RDBoard

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.DiagonalAction
open CategoryTheory MonoidalCategory Module
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.TraceBounds LeanK6.TraceBounds.External LeanK6.TraceBounds.Plank
open LeanK6.Statements.Fusion LeanK6.IntegralTensors.RegularMeridian LeanK6.RegularTrace
open scoped Kronecker TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500

variable {K H E ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Ring E] [HopfAlgebra K E]
  [Fintype ι] [DecidableEq ι] {t : Table ι} (b : Basis ι K H) (hb : Fits b t)
  (be : Basis (ι × ι) K E) (hbe : Fits be (times t t))
  (he : read be = grid (read b) (cop (read b)))

local notation "𝓔" => RepCat K E
variable {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]

def pull (R : 𝓔) : H ⊗[K] H →ₐ[K] Matrix R.V R.V K :=
  Block.actionHom (b.tensorProduct b) (times_fits b b hb hb) (toAct be hbe R.ρ)

def first (R : 𝓔) : H →ₐ[K] Matrix R.V R.V K :=
  (pull b hb be hbe R).comp Algebra.TensorProduct.includeLeft

def last (R : 𝓔) : H →ₐ[K] Matrix R.V R.V K :=
  (pull b hb be hbe R).comp Algebra.TensorProduct.includeRight

local notation "L" => first b hb be hbe
local notation "D" => last b hb be hbe
local notation "T" => pull b hb be hbe

theorem pull_basis (R : 𝓔) (i j : ι) : T R (b i ⊗ₜ[K] b j) = R.ρ (be (i,j)) := by
  rw [← Basis.tensorProduct_apply, pull,Block.basis_entry]
  rfl

theorem product (R : 𝓔) (a c : H) : L R a * D R c = T R (a ⊗ₜ[K] c) := by
  change T R (a ⊗ₜ[K] 1) * T R (1 ⊗ₜ[K] c) = _
  rw [← map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

theorem commute (R : 𝓔) (a c : H) : Commute (L R a) (D R c) := by
  change L R a * D R c = T R (1 ⊗ₜ[K] c) * T R (a ⊗ₜ[K] 1)
  rw [product,← map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

theorem product_basis (R : 𝓔) (i j : ι) : L R (b i) * D R (b j) = R.ρ (be (i,j)) :=
  (product b hb be hbe R _ _).trans (pull_basis b hb be hbe R i j)

theorem pull_maps {R S : 𝓔} (f : R ⟶ S) (x : H ⊗[K] H) :
    T S x * RepCat.mat f = RepCat.mat f * T R x := by
  rw [← (b.tensorProduct b).sum_repr x,map_sum,map_sum,Matrix.sum_mul,Matrix.mul_sum]
  refine Finset.sum_congr rfl ?_
  rintro ⟨i,j⟩ _
  rw [map_smul,map_smul,Matrix.smul_mul,Matrix.mul_smul,Basis.tensorProduct_apply,
    pull_basis,pull_basis,RepCat.maps f]

theorem first_maps {R S : 𝓔} (f : R ⟶ S) : Rep.Hom (L R) (L S) (RepCat.mat f) :=
  fun x => pull_maps b hb be hbe f (x ⊗ₜ[K] 1)

theorem last_maps {R S : 𝓔} (f : R ⟶ S) : Rep.Hom (D R) (D S) (RepCat.mat f) :=
  fun x => pull_maps b hb be hbe f (1 ⊗ₜ[K] x)

theorem maps_of_factors {R S : 𝓔} (f : Matrix S.V R.V K)
    (h : Rep.Hom (L R) (L S) f) (g : Rep.Hom (D R) (D S) f) : Rep.Hom R.ρ S.ρ f := by
  apply (mem_arrows be hbe _ _ _).mp
  rintro ⟨i,j⟩
  change f * R.ρ (be (i,j)) = S.ρ (be (i,j)) * f
  rw [← product_basis b hb be hbe,← product_basis b hb be hbe,
    Matrix.mul_assoc _ _ f,g,← Matrix.mul_assoc (L S _),h,Matrix.mul_assoc]

theorem factors (R : 𝓔) (P Q : H →ₐ[K] Matrix R.V R.V K)
    (h : ∀ i j, R.ρ (be (i,j)) = P (b i) * Q (b j)) : L R = P ∧ D R = Q := by
  let M := (LinearMap.mul' K (Matrix R.V R.V K)).comp (TensorProduct.map P.toLinearMap Q.toLinearMap)
  have m (a c : H) : M (a ⊗ₜ[K] c) = P a * Q c := by
    unfold M
    rw [LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.mul'_apply]
    rfl
  have e : (T R).toLinearMap = M := by
    apply (b.tensorProduct b).ext
    rintro ⟨i,j⟩
    rw [Basis.tensorProduct_apply,AlgHom.toLinearMap_apply,pull_basis,m,h]
  constructor
  · apply AlgHom.ext
    intro a
    change (T R).toLinearMap (a ⊗ₜ[K] 1) = P a
    rw [e,m,map_one,mul_one]
  · apply AlgHom.ext
    intro a
    change (T R).toLinearMap (1 ⊗ₜ[K] a) = Q a
    rw [e,m,map_one,one_mul]

include he in
theorem unit_factors :
    L (𝟙_ 𝓔) = Rep.unit K H ∧ D (𝟙_ 𝓔) = Rep.unit K H := by
  apply factors b hb be hbe
  intro i j
  change Rep.unit K E (be (i,j)) = Rep.unit K H (b i) * Rep.unit K H (b j)
  rw [Rep.unit_apply,Rep.unit_apply,Rep.unit_apply]
  change counit (read be) (i,j) • (1 : Matrix Unit Unit K) =
    (counit (read b) i • (1 : Matrix Unit Unit K)) *
      (counit (read b) j • (1 : Matrix Unit Unit K))
  rw [he,Matrix.smul_mul,Matrix.one_mul,smul_smul]
  rfl

def reversePair (P : H →ₐ[K] Matrix V V K) (Q : H →ₐ[K] Matrix W W K) :
    H →ₐ[K] Matrix (V × W) (V × W) K :=
  (Rep.external P Q).comp ((Algebra.TensorProduct.comm K H H).toAlgHom.comp
    (Bialgebra.comulAlgHom K H))

theorem reversePair_apply (P : H →ₐ[K] Matrix V V K) (Q : H →ₐ[K] Matrix W W K)
    {a : H} (r : Coalgebra.Repr K a (H × H)) :
    reversePair P Q a = ∑ i ∈ r.index, P (r.right i) ⊗ₖ Q (r.left i) := by
  change Rep.external P Q ((Algebra.TensorProduct.comm K H H) (Coalgebra.comul a)) = _
  rw [← r.eq,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => rfl

omit [DecidableEq ι] in
theorem reversePair_basis (P : H →ₐ[K] Matrix V V K) (Q : H →ₐ[K] Matrix W W K) (i : ι) :
    reversePair P Q (b i) =
      ∑ a, ∑ c, comul (read b) i a c • (P (b c) ⊗ₖ Q (b a)) := by
  change Rep.external P Q ((Algebra.TensorProduct.comm K H H) (Coalgebra.comul (b i))) = _
  rw [← (expansion b (b i)).eq,map_sum,map_sum]
  change ∑ i : ι × ι, _ = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  change P (b c) ⊗ₖ Q (_ • b a) = _
  rw [map_smul,Matrix.kronecker_smul]
  rfl

include he in
theorem tensor_factors (R S : 𝓔) :
    L (R ⊗ S) = Rep.pair (L R) (L S) ∧ D (R ⊗ S) = reversePair (D R) (D S) := by
  apply factors b hb be hbe
  intro i j
  change Rep.pair R.ρ S.ρ (be (i,j)) =
    Rep.pair (L R) (L S) (b i) * reversePair (D R) (D S) (b j)
  rw [pair_basis,pair_basis,reversePair_basis,he]
  simp only [Fintype.sum_prod_type,Matrix.sum_mul,Matrix.smul_mul]
  simp only [Matrix.mul_sum,Matrix.mul_smul,Finset.smul_sum,smul_smul,
    ← Matrix.mul_kronecker_mul,product_basis]
  conv_lhs => enter [2,a]; rw [Finset.sum_comm]
  conv_rhs => enter [2,a,2,c]; rw [Finset.sum_comm]
  rfl

end LeanK6.Divisibility.DiagonalAction
end
