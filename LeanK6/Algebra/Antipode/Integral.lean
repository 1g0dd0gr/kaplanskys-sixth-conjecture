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

public import LeanK6.Algebra.Double.Semisimple

public section

/-! # A dual integral without assuming bijectivity of the antipode

For the twisted regular trace formula, translations of H realize both
conjugations. We use the linear dual H* and impose no invertibility
condition on S. The second leg of Δ is acted on by S². For a normalized
two-sided integral in H the formula gives the Frobenius reconstruction
identity and the bijectivity of S.
-/
noncomputable section
namespace LeanK6.TraceBounds.AntipodeTrace

open Module Coalgebra HopfAlgebra TensorProduct LeanK6.RegularTrace Coregular

variable {K H : Type*} [Field K] [Ring H] [HopfAlgebra K H]

local notation "S" => antipode K (A := H)
local notation "ε" => counit (R := K) (A := H)

@[expose] def square (K : Type*) [Field K] {H : Type*} [Ring H] [HopfAlgebra K H] : Module.End K H :=
  (antipode K).comp (antipode K)

theorem square_apply (x : H) : square K x = S (S x) := rfl

@[simp] theorem square_mul (x y : H) : square K (x*y) = square K x * square K y := by
  simp only [square_apply, antipode_product K]

@[simp] theorem square_one : square K (1:H) = 1 := by simp [square_apply]

@[simp] theorem counit_square (x : H) : ε (square K x) = ε x := by simp [square_apply]

theorem square_comul {x : H} (r : Repr K x (H × H)) :
    comul (R := K) (square K x) =
      ∑ i ∈ r.index, square K (r.left i) ⊗ₜ[K] square K (r.right i) := by
  let D := (TensorProduct.map S S).comp (TensorProduct.comm K H H).toLinearMap
  have h (z : H) : comul (R := K) (S z) = D (comul z) := by
    rw [antipode_comul,← (ℛ K z).eq]
    simp only [D,map_sum,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,TensorProduct.comm_tmul,
      TensorProduct.map_tmul]
  rw [square_apply,h,h,← r.eq]
  simp only [D,map_sum,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,TensorProduct.comm_tmul,
    TensorProduct.map_tmul,square_apply]

/-- The other coregular translation: (f ⊗ id) Δ. -/
@[expose] def side (f : Dual K H) : Module.End K H :=
  ((TensorProduct.lid K H).toLinearMap.comp (f.rTensor H)).comp comul

theorem side_apply (f : Dual K H) {x : H} (r : Repr K x (H × H)) :
    side f x = ∑ i ∈ r.index, f (r.left i) • r.right i := by
  rw [side,LinearMap.comp_apply,← r.eq,map_sum]
  simp only [LinearMap.comp_apply,LinearMap.rTensor_tmul,LinearEquiv.coe_toLinearMap,
    TensorProduct.lid_tmul]

theorem side_prod (f : Dual K H) {x y : H} (q : Repr K x (H × H)) (r : Repr K y (H × H)) :
    side f (x*y) =
      ∑ i ∈ q.index, ∑ j ∈ r.index,
        f (q.left i * r.left j) • (q.right i * r.right j) := by
  rw [side,LinearMap.comp_apply,Bialgebra.comul_mul,← q.eq,← r.eq]
  simp only [Finset.sum_mul,Finset.mul_sum,map_sum,Algebra.TensorProduct.tmul_mul_tmul,
    LinearMap.comp_apply,LinearMap.rTensor_tmul,LinearEquiv.coe_toLinearMap,TensorProduct.lid_tmul]
  rw [Finset.sum_comm]

theorem cancel_three {A : Type*} [AddCommMonoid A] [Module K A]
    {y : H} (r : Repr K y (H × H))
    (f : H →ₗ[K] H →ₗ[K] A)
    (hf : ∀ z : H, ∑ i ∈ (ℛ K z).index, f ((ℛ K z).left i) ((ℛ K z).right i) =
      ε z • f 1 1) :
    ∑ i ∈ r.index, ∑ j ∈ (ℛ K (r.right i)).index,
      f (r.left i) ((ℛ K (r.right i)).left j) ⊗ₜ[K] (ℛ K (r.right i)).right j =
    f 1 1 ⊗ₜ[K] y := by
  have h := congrArg (((TensorProduct.lift f).rTensor H).comp
    (TensorProduct.assoc K H H H).symm.toLinearMap)
    (sum_tmul_tmul_eq r (fun i => ℛ K (r.left i)) (fun i => ℛ K (r.right i)))
  simp only [map_sum,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,TensorProduct.assoc_symm_tmul,
    LinearMap.rTensor_tmul,TensorProduct.lift.tmul] at h
  rw [← h]
  simp only [← TensorProduct.sum_tmul,hf,TensorProduct.smul_tmul,
    ← TensorProduct.tmul_sum,sum_counit_smul]

theorem cancel_lr {y : H} (r : Repr K y (H × H)) :
    ∑ i ∈ r.index, ∑ j ∈ (ℛ K (r.right i)).index,
      (r.left i * S ((ℛ K (r.right i)).left j)) ⊗ₜ[K] (ℛ K (r.right i)).right j =
    (1:H) ⊗ₜ[K] y := by
  let f := (LinearMap.mul K H).compl₂ S
  have h : f 1 1 = (1:H) := by simp [f]
  rw [← h]
  apply cancel_three r f
  intro z
  rw [h]
  exact sum_mul_antipode_eq_smul _

theorem cancel_twisted {y : H} (r : Repr K y (H × H)) :
    ∑ i ∈ r.index, ∑ j ∈ (ℛ K (r.right i)).index,
      (square K ((ℛ K (r.right i)).left j) * S (r.left i)) ⊗ₜ[K]
        (ℛ K (r.right i)).right j =
    (1:H) ⊗ₜ[K] y := by
  have h := congrArg ((S).rTensor H) (cancel_lr r)
  simpa only [map_sum,LinearMap.rTensor_tmul,antipode_product K,antipode_one,square_apply] using h

variable {ι : Type*} [Fintype ι] (b : Basis ι K H)

@[expose] def pre (i : ι) := side ((b.coord i).comp S)
@[expose] def post (f : Dual K H) (i : ι) := side (atRight f (b i))

theorem pre_sum (u x : H) (f : Dual K H) :
    (∑ i, f (u * b i) • pre b i x) = side ((f.comp (LinearMap.mulLeft K u)).comp S) x := by
  let r := ℛ K x
  simp only [pre,side_apply _ r,Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_smul]
  congr 1
  have h := congrArg (f.comp (LinearMap.mulLeft K u)) (b.sum_repr (S (r.left j)))
  simpa only [map_sum,map_smul,smul_eq_mul,LinearMap.comp_apply,LinearMap.mulLeft_apply,
    Basis.coord_apply,mul_comm] using h

theorem conjugate_side (f : Dual K H) (x : H) :
    Algebra.lmul K H (side (f.comp S) x) =
      ∑ i, (pre b i * Algebra.lmul K H x) * post b f i := by
  ext y
  let q := ℛ K x
  let r := ℛ K y
  change side (f.comp S) x * y = _
  simp only [post,LinearMap.sum_apply,mul_apply_eq_comp,side_apply _ r,map_sum,map_smul,
    atRight,LinearMap.comp_apply,LinearMap.mulRight_apply]
  rw [Finset.sum_comm]
  simp only [pre_sum]
  simp_rw [show ∀ z, Algebra.lmul K H x z = x*z from fun _ => rfl]
  simp_rw [fun i => side_prod ((f.comp (LinearMap.mulLeft K (r.left i))).comp S)
    q (ℛ K (r.right i))]
  rw [Finset.sum_comm (s := r.index)]
  rw [side_apply _ q,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  let T := (LinearMap.mulLeft K (q.right i)).comp
    ((TensorProduct.lid K H).toLinearMap.comp ((atRight f (S (q.left i))).rTensor H))
  have h := congrArg T (cancel_lr r)
  simpa only [T,atRight,map_sum,LinearMap.comp_apply,LinearMap.rTensor_tmul,
    LinearEquiv.coe_toLinearMap,TensorProduct.lid_tmul,LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply,antipode_product K, mul_assoc,one_mul,mul_smul_comm,
    smul_mul_assoc] using h.symm

theorem post_sum (f : Dual K H) (y : H) :
    (∑ i, post b f i * square K * pre b i : Module.End K H) y = f 1 • square K y := by
  let r := ℛ K y
  have h := congrArg ((square K).comp ((TensorProduct.lid K H).toLinearMap.comp (f.rTensor H)))
    (cancel_twisted r)
  simp only [map_sum,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul,map_smul] at h
  simp only [LinearMap.sum_apply, mul_apply_eq_comp,pre,side_apply _ r,map_sum,map_smul,
    LinearMap.comp_apply]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro j _
  let s := ℛ K (r.right j)
  have hs : comul (R := K) (square K (r.right j)) =
      ∑ l ∈ s.index, square K (s.left l) ⊗ₜ[K] square K (s.right l) :=
    square_comul s
  simp only [post, side,LinearMap.comp_apply,hs,map_sum,LinearEquiv.coe_toLinearMap,
    LinearMap.rTensor_tmul,TensorProduct.lid_tmul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.sum_smul]
  congr 1
  have ht := congrArg (f.comp (LinearMap.mulLeft K (square K (s.left t))))
    (b.sum_repr (S (r.left j)))
  simpa only [map_sum,map_smul,smul_eq_mul,LinearMap.comp_apply,LinearMap.mulLeft_apply,
    Basis.coord_apply,atRight,LinearMap.mulRight_apply] using ht

/-- The twisted regular trace Λ(x)=Tr(LₓS²). -/
@[expose] def dualTrace (K : Type*) [Field K] {H : Type*} [Ring H] [HopfAlgebra K H] : Dual K H :=
  (LinearMap.trace K H).comp ((LinearMap.mulRight K (square K)).comp
    (Algebra.lmul K H).toLinearMap)

theorem dualTrace_apply (x : H) :
    dualTrace K x = LinearMap.trace K H (Algebra.lmul K H x * square K) := rfl

variable [Module.Finite K H]

theorem twist_invariant (f : Dual K H) (x : H) :
    dualTrace K (side (f.comp S) x) = f 1 * dualTrace K x := by
  let B := Module.finBasis K H
  let T := LinearMap.trace K H
  let X := Algebra.lmul K H x
  have h : ∑ i, post B f i * square K * pre B i = f 1 • square K := by
    ext y
    exact post_sum B f y
  rw [dualTrace_apply,conjugate_side B,Finset.sum_mul,map_sum]
  calc
    _ = ∑ i, T ((post B f i * square K * pre B i) * X) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc (pre B i * X), mul_assoc (post B f i * square K)]
      exact LinearMap.trace_mul_comm K _ _
    _ = _ := by
      rw [← map_sum,← Finset.sum_mul,h,smul_mul_assoc,map_smul,smul_eq_mul,
        LinearMap.trace_mul_comm K (square K)]
      rfl

theorem dualTrace_move (x : H) :
    move (dualTrace K) x = dualTrace K x • (1:H) := by
  let U : H →ₗ[K] H := (dualTrace K).smulRight (1:H)
  have h : conv S U = U := by
    ext y
    let r := ℛ K y
    let B := Module.finBasis K H
    apply B.ext_elem
    intro i
    rw [← Basis.coord_apply,← Basis.coord_apply,conv_apply]
    have hi := twist_invariant (B.coord i) y
    rw [side_apply _ r] at hi
    simp only [U,LinearMap.smulRight_apply,map_sum,map_smul,smul_eq_mul,
      LinearMap.comp_apply,mul_smul_comm,mul_one,mul_comm] at hi ⊢
    exact hi
  have ha : conv (LinearMap.id : H →ₗ[K] H) S = convUnit :=
    conv_antipode_right (AlgHom.id K H)
  have h' : conv (LinearMap.id : H →ₗ[K] H) U = U := by
    conv_lhs => arg 2; rw [← h]
    rw [← conv_assoc,ha,convUnit_left]
  have hh := LinearMap.congr_fun h' x
  rw [conv_apply] at hh
  rw [move_apply _ (ℛ K x)]
  simpa only [U,LinearMap.smulRight_apply,LinearMap.id_apply,mul_smul_comm,mul_one] using hh

omit [Module.Finite K H] in
theorem dualTrace_twist (x y : H) : dualTrace K (x*y) = dualTrace K (y * square K x) := by
  have he : square K * Algebra.lmul K H x = Algebra.lmul K H (square K x) * square K := by
    ext z
    exact square_mul x z
  rw [dualTrace_apply,dualTrace_apply,map_mul (Algebra.lmul K H),map_mul (Algebra.lmul K H),mul_assoc,
    LinearMap.trace_mul_comm K (Algebra.lmul K H x),mul_assoc,he,mul_assoc]

/-- An integral in the original Hopf algebra, of counit one. -/
structure Integral (K H : Type*) [Field K] [Ring H] [HopfAlgebra K H] where
  e : H
  eps : counit (R := K) e = 1
  left : ∀ x : H, x*e = counit (R := K) x • e
  right : ∀ x : H, e*x = counit (R := K) x • e

private theorem reg_idempotent_ne_zero (k : Type*) [Field k] [CharZero k] {A : Type*}
    [Ring A] [Algebra k A] [Module.Finite k A] (e : A) (hne : e ≠ 0) (he : e * e = e) :
    reg k A e ≠ 0 := by
  let f : Module.End k A := Algebra.lmul k A e
  have hu : f 1 = e := mul_one _
  have : Nontrivial (LinearMap.range f) :=
    ⟨⟨⟨e,1,hu⟩,0,fun h => hne (congrArg Subtype.val h)⟩⟩
  have hid : f.rangeRestrict.comp (LinearMap.range f).subtype = LinearMap.id := by
    ext ⟨v,w,hw⟩
    subst v
    change e * (e * w) = e * w
    rw [← mul_assoc,he]
  change LinearMap.trace k A ((LinearMap.range f).subtype.comp f.rangeRestrict) ≠ 0
  rw [LinearMap.trace_comp_comm',hid,LinearMap.trace_id]
  exact Nat.cast_ne_zero.mpr (finrank_pos_iff.mpr inferInstance).ne'

theorem reg_separates [CharZero K] [IsSemisimpleRing H] {x : H}
    (h : ∀ y, reg K H (y*x) = 0) : x = 0 := by
  -- A complement to Hx makes its projection of 1 an idempotent e.
  -- Every vector a in Hx satisfies a = a e, so if x ≠ 0 then e ≠ 0.
  let I : Ideal H := Submodule.span H {x}
  obtain ⟨J, hJ⟩ := exists_isCompl I
  have ho : (1 : H) ∈ I ⊔ J := by rw [hJ.sup_eq_top]; trivial
  obtain ⟨e, he, f, hf, heq⟩ := Submodule.mem_sup.mp ho
  have fix (a : H) (ha : a ∈ I) : a * e = a := by
    have hz : a * f = 0 := by
      apply Submodule.disjoint_def.mp hJ.disjoint
      · have hs : a * e + a * f = a := by rw [← mul_add, heq, mul_one]
        rw [eq_sub_of_add_eq' hs]
        exact I.sub_mem ha (I.mul_mem_left a he)
      · exact J.mul_mem_left a hf
    calc
      _ = a * (e + f) := by rw [mul_add, hz, add_zero]
      _ = a := by rw [heq, mul_one]
  obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp he
  have hz : reg K H e = 0 := by rw [← hy]; exact h y
  have he0 : e = 0 := by
    by_contra hn
    exact reg_idempotent_ne_zero K e hn (fix e he) hz
  simpa [he0] using (fix x (Submodule.subset_span (Set.mem_singleton x))).symm

theorem exists_integral [CharZero K] [IsSemisimpleRing H] : Nonempty (Integral K H) := by
  obtain ⟨e,hε,h⟩ := normalized_integral K H
  refine ⟨⟨e,hε,h,?_⟩⟩
  intro x
  apply sub_eq_zero.mp
  apply reg_separates (K := K)
  intro y
  rw [mul_sub,← mul_assoc,h,smul_mul_assoc,mul_smul_comm,h,map_sub,map_smul,
    reg_comm K e x,h,map_smul,map_smul,map_smul,smul_comm,sub_self]

namespace Integral

variable (E : Integral K H)

theorem trace_e : dualTrace K E.e = 1 := by
  have h : Algebra.lmul K H E.e * square K = (ε).smulRight E.e := by
    ext x
    exact (E.right (square K x)).trans (by rw [counit_square]; rfl)
  rw [dualTrace_apply,h,LinearMap.trace_smulRight,E.eps]

omit [Module.Finite K H] in
/-- The dual basis computation for any left integral on H*. -/
theorem reconstruct (f : Dual K H)
    (hf : ∀ x, move f x = f x • (1:H)) (x : H) (r : Repr K E.e (H × H)) :
    (∑ i ∈ r.index, f (r.right i * x) • S (r.left i)) = f E.e • x := by
  let q := ℛ K x
  have h₁ (i : H × H) : S (r.left i) * move f (r.right i * x) =
      f (r.right i*x) • S (r.left i) := by rw [hf,mul_smul_comm,mul_one]
  simp_rw [← h₁,fun i => move_prod f (ℛ K (r.right i)) q, Finset.mul_sum]
  let T (y : H) (z : H) : H ⊗[K] H →ₗ[K] H :=
    (LinearMap.mulRight K y).comp (contract (atRight f z))
  have aux :
      ∑ i ∈ r.index, ∑ j ∈ (ℛ K (r.right i)).index,
        (S (r.left i) * (ℛ K (r.right i)).left j) ⊗ₜ[K] (ℛ K (r.right i)).right j =
      (1:H) ⊗ₜ[K] E.e := by
    let F := (LinearMap.mul K H).comp S
    have hF : F 1 1 = (1:H) := by simp [F]
    rw [← hF]
    apply cancel_three r F
    intro z
    rw [hF]
    exact sum_antipode_mul_eq_smul _
  have ht := congrArg (∑ i ∈ q.index, T (q.left i) (q.right i) : H ⊗[K] H →ₗ[K] H) aux
  simp only [LinearMap.sum_apply,T,map_sum,LinearMap.comp_apply,LinearMap.mulRight_apply,
    contract_apply,atRight,one_mul, E.right,map_smul,smul_eq_mul,mul_assoc] at ht
  conv_rhs at ht =>
    simp only [mul_comm _ (f E.e),← smul_smul,← Finset.smul_sum]
  have he : ∑ i ∈ q.index, ε (q.right i) • q.left i = x := by
    simpa only [map_sum,TensorProduct.rid_tmul,one_smul] using
      congrArg (TensorProduct.rid K H) (sum_tmul_counit_eq q)
  rw [he] at ht
  simpa only [mul_smul_comm,mul_assoc] using ht

theorem expand (x : H) (r : Repr K E.e (H × H)) :
    (∑ i ∈ r.index, dualTrace K (r.right i * x) • S (r.left i)) = x := by
  rw [E.reconstruct _ dualTrace_move x r,E.trace_e,one_smul]

include E in
theorem antipode_surjective : Function.Surjective S := by
  intro x
  let r := ℛ K E.e
  refine ⟨∑ i ∈ r.index, dualTrace K (r.right i * x) • r.left i, ?_⟩
  rw [map_sum]
  simp only [map_smul,E.expand x r]

include E in
theorem antipode_bijective : Function.Bijective S :=
  ⟨LinearMap.injective_iff_surjective.mpr E.antipode_surjective, E.antipode_surjective⟩

theorem antipode_e : S E.e = E.e := by
  obtain ⟨x,hx⟩ := E.antipode_surjective E.e
  have h := congrArg ε hx
  rw [counit_antipode,E.eps] at h
  have h' := congrArg S (E.left x)
  rw [antipode_product,hx,map_smul,h,one_smul] at h'
  rw [← h',E.left,counit_antipode,E.eps,one_smul]

include E in
theorem separates {x : H} (h : ∀ y, dualTrace K (y*x) = 0) : x = 0 := by
  have he := E.expand x (ℛ K E.e)
  simp only [h,zero_smul,Finset.sum_const_zero] at he
  exact he.symm

end Integral
end LeanK6.TraceBounds.AntipodeTrace
