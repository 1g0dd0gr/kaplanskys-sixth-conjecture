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

public import LeanK6.TensorNorms.Filtrations.Path

@[expose] public section

/-!
# The image of a contracted representative lies in T (§6.2)

Contracting the exterior L⊗R by a linear functional gives a matrix on P. The defining
equations of the pullback in the determinant comparison imply the equations of T for
each such matrix. Coevaluation is unnormalized throughout.
-/

noncomputable section
namespace LeanK6.Flag.TensorSlots
open LeanK6.Orthogonal LeanK6.PartialTrace Module Matrix Coev
open scoped TensorProduct

variable {K L R P B : Type} [Field K] [AddCommGroup L] [Module K L]
    [AddCommGroup R] [Module K R] [Fintype P] [DecidableEq P]
    [Fintype B] [DecidableEq B]

abbrev Total (K L R P : Type) [Field K]
    [AddCommGroup L] [Module K L] [AddCommGroup R] [Module K R] :=
  (L ⊗[K] (P → K)) ⊗[K] ((P → K) ⊗[K] R)

abbrev Fiber (q : Matrix B P K) (L R : Type)
    [AddCommGroup L] [Module K L] [AddCommGroup R] [Module K R] :=
  insertionSpace (leftOut q L R) (ins K P L R) (rightIn q L R)

abbrev underlying (q : Matrix B P K) (L R : Type)
    [AddCommGroup L] [Module K L] [AddCommGroup R] [Module K R] :=
  insertImage (leftOut q L R) (ins K P L R) (rightIn q L R)

abbrev drop (q : Matrix B P K) (L R : Type)
    [AddCommGroup L] [Module K L] [AddCommGroup R] [Module K R] :=
  contract (leftOut q L R) (ins K P L R) (rightIn q L R)

/-- Evaluate the exterior while retaining an operator on P. -/
def sliceMap (d : Dual K (L ⊗[K] R)) (x : Total K L R P) : (P → K) →ₗ[K] (P → K) where
  toFun p j := d (TensorProduct.map (takeLeft (LinearMap.proj j) L)
    (takeRight (dualModel K P) p R) x)
  map_add' p q := by
    ext j
    have hu : takeRight (dualModel K P) (p+q) R =
        takeRight (dualModel K P) p R + takeRight (dualModel K P) q R := by
      apply TensorProduct.ext'
      intro v r
      simp only [takeRight, LinearMap.comp_apply,TensorProduct.map_tmul,LinearEquiv.coe_toLinearMap,
        TensorProduct.lid_tmul,Dual.eval_apply,map_add,add_smul,LinearMap.add_apply]
    simp only [hu,TensorProduct.map_add_right,LinearMap.add_apply,map_add,Pi.add_apply]
  map_smul' c p := by
    ext j
    have hu : takeRight (dualModel K P) (c • p) R =
        c • takeRight (dualModel K P) p R := by
      apply TensorProduct.ext'
      intro v r
      simp only [takeRight, LinearMap.comp_apply,TensorProduct.map_tmul,LinearEquiv.coe_toLinearMap,
        TensorProduct.lid_tmul,Dual.eval_apply,map_smul,smul_eq_mul,smul_smul,LinearMap.smul_apply]
    simp only [hu,TensorProduct.map_smul_right,LinearMap.smul_apply,map_smul,Pi.smul_apply,
      RingHom.id_apply]

def sliced (d : Dual K (L ⊗[K] R)) (x : Total K L R P) : Matrix P P K :=
  LinearMap.toMatrix' (sliceMap d x)

theorem sliced_eval (d : Dual K (L ⊗[K] R)) (x : Total K L R P)
    (p : P → K) (l : Dual K (P → K)) :
    l (sliced d x *ᵥ p) = d (TensorProduct.map (takeLeft l L)
      (takeRight (dualModel K P) p R) x) := by
  rw [sliced, LinearMap.toMatrix'_mulVec]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    have h : sliceMap d (x+y) p = sliceMap d x p + sliceMap d y p := by
      ext j
      simp [sliceMap]
    rw [h,map_add,hx,hy,map_add,map_add]
  | tmul x y =>
    induction x using TensorProduct.inductionOn with
    | add x z hx hz =>
      rw [TensorProduct.add_tmul]
      have h : sliceMap d (x ⊗ₜ[K] y + z ⊗ₜ[K] y) p =
          sliceMap d (x ⊗ₜ[K] y) p + sliceMap d (z ⊗ₜ[K] y) p := by
        ext j
        simp [sliceMap]
      rw [h,map_add,hx,hz,map_add,map_add]
    | tmul z v =>
      let a := d (z ⊗ₜ[K] (takeRight (dualModel K P) p R y))
      have h : sliceMap d ((z ⊗ₜ[K] v) ⊗ₜ[K] y) p = a • v := by
        ext j
        simp only [sliceMap,LinearMap.coe_mk,AddHom.coe_mk,TensorProduct.map_tmul,takeLeft,
          LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,TensorProduct.rid_tmul,LinearMap.proj_apply,
          LinearMap.id_apply,← TensorProduct.smul_tmul',map_smul,Pi.smul_apply,smul_eq_mul,a,mul_comm]
      rw [h,map_smul,TensorProduct.map_tmul]
      simp only [takeLeft,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,TensorProduct.map_tmul,
        TensorProduct.rid_tmul,LinearMap.id_apply,← TensorProduct.smul_tmul',map_smul,smul_eq_mul,a,mul_comm]

theorem sliced_ins (d : Dual K (L ⊗[K] R)) (z : L ⊗[K] R) (p : P → K) :
    sliced d (ins K P L R z) *ᵥ p = d z • p := by
  ext j
  have h := sliced_eval d (ins K P L R z) p (LinearMap.proj j)
  rw [LinearMap.proj_apply] at h
  rw [h]
  clear h
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add,map_add,map_add,hx,hy,map_add,add_smul,Pi.add_apply]
  | tmul x y =>
    simp only [ins,insert_pure,map_sum,TensorProduct.map_tmul,takeLeft,takeRight,
      LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,TensorProduct.lid_tmul,TensorProduct.rid_tmul,
      LinearMap.proj_apply,Dual.eval_apply,LinearEquiv.symm_apply_apply,Basis.dualBasis_apply,
      Pi.basisFun_repr,Pi.basisFun_apply,Pi.single_apply]
    simp [TensorProduct.tmul_smul,mul_comm]
    rw [Fintype.sum_eq_single j]
    · simp
    · intro k hk
      simp [Ne.symm hk]

variable {q : Matrix B P K}

/-- The right restriction is precisely the annihilation of ker q. -/
theorem kills (d : Dual K (L ⊗[K] R)) (z : Fiber q L R)
    (p : P → K) (hp : q *ᵥ p = 0) :
    sliced d (underlying q L R z) *ᵥ p = 0 := by
  have hzero : (takeRight (dualModel K P) p R).comp
      (right (dualModel K P) (dualModel K B) q.mulVecLin R) = 0 := by
    apply TensorProduct.ext'
    intro y u
    simp only [right,takeRight,LinearMap.comp_apply,TensorProduct.map_tmul,LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply,TensorProduct.lid_tmul,Dual.eval_apply,LinearMap.dualMap_apply,
      mulVecLin_apply,hp,map_zero,zero_smul,LinearMap.zero_apply]
  ext j
  have h := sliced_eval d (underlying q L R z) p (LinearMap.proj j)
  rw [LinearMap.proj_apply] at h
  rw [h]
  let S := s (dualModel K P) (dualModel K B) q.mulVecLin R
  have ht : (takeRight (dualModel K P) p R).comp S.subtype = 0 := by
    apply LinearMap.ext
    rintro ⟨y,⟨x,rfl⟩⟩
    exact LinearMap.congr_fun hzero x
  simp only [underlying,insertImage,LinearMap.comp_apply,rightIn,TensorCut.subR,
    TensorProduct.map_map,LinearMap.comp_id]
  change d (TensorProduct.map _ ((takeRight (dualModel K P) p R).comp S.subtype) _) = _
  rw [ht]
  simp

omit [Fintype B] [DecidableEq B] in
/-- The left quotient remembers exactly q applied to each coefficient. -/
theorem sliced_left (d : Dual K (L ⊗[K] R)) (x y : Total K L R P)
    (he : leftOut q L R x = leftOut q L R y) : q * sliced d x = q * sliced d y := by
  have hx : TensorProduct.map (left q.mulVecLin L) LinearMap.id x =
      TensorProduct.map (left q.mulVecLin L) LinearMap.id y := by
    rw [← recover_out,← recover_out]
    exact congrArg (TensorProduct.map (recover q.mulVecLin L) LinearMap.id) he
  apply Matrix.ext_of_mulVec_single
  intro i
  let p : P → K := Pi.single i 1
  rw [← mulVec_mulVec,← mulVec_mulVec]
  ext j
  let z : Dual K (B → K) := LinearMap.proj j
  let l := z.comp q.mulVecLin
  change l (sliced d x *ᵥ p) = l (sliced d y *ᵥ p)
  rw [sliced_eval,sliced_eval]
  have hz : (takeLeft z L).comp (left q.mulVecLin L) = takeLeft l L := by
    apply TensorProduct.ext'
    intro u v
    simp only [takeLeft,left,l,LinearMap.comp_apply,TensorProduct.map_tmul,
      LinearMap.id_apply,LinearEquiv.coe_toLinearMap,TensorProduct.rid_tmul]
  have h := congrArg (TensorProduct.map (takeLeft z L) (takeRight (dualModel K P) p R)) hx
  simp only [TensorProduct.map_map,hz,LinearMap.comp_id] at h
  exact congrArg d h

/-- The scalar from contracting the first T in the pullback agrees with the one obtained
by applying q to the bent operator. -/
theorem scalar (d : Dual K (L ⊗[K] R)) (x : Fiber q L R) :
    q * sliced d (underlying q L R x) = d (drop q L R x) • q := by
  have he : leftOut q L R (underlying q L R x) =
      leftOut q L R (ins K P L R (drop q L R x)) :=
    ((insertionSpace_mem _ _ _ _).mp x.property).symm
  rw [sliced_left d _ _ he]
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec,sliced_ins,Matrix.mulVec_smul,Matrix.smul_mulVec]

section Ports
variable {X : Type*} {Source Target Y : Type}
    [AddCommGroup Source] [Module K Source] [AddCommGroup Target] [Module K Target]
    [AddCommGroup Y] [Module K Y]
    {G : Aux K X P} {old new : Y → WithTop ℝ}
    {a : Source → WithTop ℝ} {b : Target → WithTop ℝ}

/-- Coordinates of the bending isomorphism on the chosen auxiliary word. A test index can
first act on the representative and then evaluate an exterior covector. The required
square tracks action through contraction. The two isometries of the bending map give
the norm identities. -/
structure Bend (G : Aux K X P) (q : Matrix B P K) (L R : Type)
    [AddCommGroup L] [Module K L] [AddCommGroup R] [Module K R]
    (a : Source → WithTop ℝ) (b : Target → WithTop ℝ) (reduce : Source →ₗ[K] Target) where
  label : G.Label
  test : Fin (G.size label) → Dual K (L ⊗[K] R)
  before : Source → Fin (G.size label) → Fiber q L R
  after : Target → Fin (G.size label) → L ⊗[K] R
  compatible : ∀ u j, drop q L R (before u j) = after (reduce u) j
  admissiblePair : ∀ u, G.goodPair label (fun j =>
    sliced (test j) (underlying q L R (before u j)))
  admissibleRow : ∀ v, G.goodRow label (fun j => test j (after v j))
  zero : G.row label 0 = ⊤
  isoPair : ∀ u, G.pair label (fun j =>
    sliced (test j) (underlying q L R (before u j))) = a u
  isoRow : ∀ v, G.row label (fun j => test j (after v j)) = b v

/-- The bending data and two quotient maps give the quotient and scalar constraints of
`Port`. -/
def Bend.port {reduce : Source →ₗ[K] Target} (D : Bend G q L R a b reduce)
    (p : Target →ₗ[K] Y)
    (hp : IsQuotient (p.comp reduce) a old) (hp' : IsQuotient p b new) :
    Port G q old new where
  Source := Source
  Target := Target
  left := p.comp reduce
  right := p
  reduce := reduce
  square _ := rfl
  label := D.label
  pair u j := sliced (D.test j) (underlying q L R (D.before u j))
  row v j := D.test j (D.after v j)
  goodPair := D.admissiblePair
  goodRow := D.admissibleRow
  zeroRow := D.zero
  sourceNorm := by
    convert hp using 1
    exact funext D.isoPair
  targetNorm := by
    convert hp' using 1
    exact funext D.isoRow
  kills u j := kills (D.test j) (D.before u j)
  scalar u j := by rw [scalar,D.compatible]

end Ports


end LeanK6.Flag.TensorSlots

end

noncomputable section
namespace LeanK6.Flag.TensorSlots
open LeanK6.Orthogonal LeanK6.PartialTrace LeanK6.Flag.TensorCut Module
open scoped TensorProduct

variable {K : Type} [Field K] {w : AddValuation K (WithTop ℝ)}
    {P B Y : Type} [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
    [AddCommGroup Y] [Module K Y] {X : Type*}
    {G : Aux K X P} {q : Matrix B P K}
    {old new : Y → WithTop ℝ}

/-- At each step the contractions act on representatives before passage to the common
exterior quotient. -/
inductive Contraction (G : Aux K X P) (q : Matrix B P K)
    (w : AddValuation K (WithTop ℝ)) (old new : Y → WithTop ℝ) : Prop
  | byBend {Source Target L R : Type}
      [AddCommGroup Source] [Module K Source] [FiniteDimensional K Source]
      [AddCommGroup Target] [Module K Target]
      [AddCommGroup L] [Module K L] [AddCommGroup R] [Module K R]
      {a : Source → WithTop ℝ} {b : Target → WithTop ℝ}
      {reduce : Source →ₗ[K] Target}
      (ha : IsNorm w a) (D : Bend G q L R a b reduce)
      (p : Target →ₗ[K] Y) (hp : IsQuotient (p.comp reduce) a old)
      (hp' : IsQuotient p b new) : Contraction G q w old new

theorem Contraction.port (balls : ScalarBalls w) (full : Function.Surjective w)
    (D : Contraction G q w old new) : IsNorm w old ∧ Nonempty (Port G q old new) := by
  cases D with
  | byBend ha d p hp hp' => exact ⟨hp.norm ha balls full,⟨d.port p hp hp'⟩⟩

end LeanK6.Flag.TensorSlots

end
