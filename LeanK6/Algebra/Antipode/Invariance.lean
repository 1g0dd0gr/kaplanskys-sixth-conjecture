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

public import LeanK6.Algebra.Antipode.Realization

public section

/-! # The two invariances of the concrete partial trace (§7.2)

Cyclicity compares an ordinary convolution inverse in the operator
algebra with its reversed version. The involutivity of the antipode is
required here, but not for constructing the action itself.
-/

noncomputable section
namespace LeanK6.TraceBounds.Diagonal

open Module Coalgebra HopfAlgebra TensorProduct LeanK6.RegularTrace

variable {K H X U : Type*} [Field K] [Ring H] [HopfAlgebra K H]
  [AddCommGroup X] [Module K X] [AddCommGroup U] [Module K U]

theorem trace_of_covariant (M L V : H →ₗ[K] End K X) (T : End K X)
    (inv : conv L V = convUnit)
    (rev : ∀ h : H, ∑ j ∈ (ℛ K h).index, V ((ℛ K h).right j) * L ((ℛ K h).left j) =
      counit (R := K) h • (1 : End K X))
    (act : ∀ a, conv M L a = L a * T) (h : H) :
    LinearMap.trace K X (M h) = counit (R := K) h * LinearMap.trace K X T := by
  let r := ℛ K h
  let tr := LinearMap.trace K X
  have he : M = conv (conv M L) V := by rw [conv_assoc,inv,convUnit_right]
  rw [he,conv_apply,map_sum]
  calc
    _ = ∑ j ∈ r.index, tr ((V (r.right j) * L (r.left j)) * T) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [act,mul_assoc (V (r.right j))]
      exact LinearMap.trace_mul_comm K _ _
    _ = _ := by
      rw [← map_sum,← Finset.sum_mul,rev,smul_mul_assoc,one_mul,map_smul,smul_eq_mul]

theorem reverse_cancel' (hs : Function.Involutive (antipode K (A := H))) (h : H) :
    ∑ j ∈ (ℛ K h).index, (ℛ K h).right j * antipode K ((ℛ K h).left j) =
      counit (R := K) h • (1:H) := by
  have e := congrArg (antipode K) (sum_mul_antipode_eq_smul (ℛ K h))
  simpa only [map_sum,antipode_product K,hs _,map_smul,antipode_one] using e

theorem trace_left_general (M : H →ₗ[K] End K X) (L : H →ₐ[K] End K X) (T : End K X)
    (hs : Function.Involutive (antipode K (A := H)))
    (act : ∀ a, conv M L.toLinearMap a = L a * T) (h : H) :
    LinearMap.trace K X (M h) = counit (R := K) h * LinearMap.trace K X T := by
  refine trace_of_covariant M L.toLinearMap (L.toLinearMap.comp (antipode K)) T
    (conv_antipode_right L) ?_ act h
  intro a
  simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,← map_mul,← map_sum,
    reverse_cancel (ℛ K a) hs,map_smul,map_one]

theorem trace_right_general (M : H →ₗ[K] End K X) (L : H →ₐ[K] End K X) (T : End K X)
    (hs : Function.Involutive (antipode K (A := H)))
    (act : ∀ a, conv M (L.toLinearMap.comp (antipode K)) a = L (antipode K a) * T) (h : H) :
    LinearMap.trace K X (M h) = counit (R := K) h * LinearMap.trace K X T := by
  refine trace_of_covariant M (L.toLinearMap.comp (antipode K)) L.toLinearMap T
    (conv_antipode_left L) ?_ act h
  intro a
  simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,← map_mul,← map_sum,
    reverse_cancel' hs,map_smul,map_one]

variable (ρ : H →ₐ[K] Module.End K U)

@[expose] def kernel (η : Dual K U) (v : U) : End K (Dual K H) :=
  (diagonalMap ρ).comp (((TensorProduct.mk K _ _).flip v).comp
    (TensorProduct.mk K _ _ η))

theorem kernel_apply (η : Dual K U) (l : Dual K H) (v : U) :
    kernel ρ η v l = diagonalMap ρ (pureTensor η l v) := rfl

@[expose] def invariantTrace (η : Dual K U) (v : U) := LinearMap.trace K (Dual K H) (kernel ρ η v)

@[expose] def firstCoeffs (η : Dual K U) (v : U) : H →ₗ[K] End K (Dual K H) where
  toFun h := kernel ρ (dualAction K H ρ h η) v
  map_add' a b := by
    ext l h
    simp only [kernel_apply,pureTensor,map_add,LinearMap.add_apply, TensorProduct.add_tmul]
  map_smul' c a := by
    ext l h
    simp only [kernel_apply,pureTensor,map_smul,LinearMap.smul_apply,
      ← TensorProduct.smul_tmul',RingHom.id_apply]

@[expose] def secondCoeffs (η : Dual K U) (v : U) : H →ₗ[K] End K (Dual K H) where
  toFun h := kernel ρ η (ρ (antipode K h) v)
  map_add' a b := by
    ext l h
    simp only [kernel_apply,pureTensor,map_add,LinearMap.add_apply,TensorProduct.tmul_add]
  map_smul' c a := by
    ext l h
    simp only [kernel_apply,pureTensor,map_smul,LinearMap.smul_apply,
      TensorProduct.tmul_smul,RingHom.id_apply]

theorem covariant_left (η : Dual K U) (v : U) (h : H) :
    conv (firstCoeffs ρ η v) (leftAction K H).toLinearMap h =
      leftAction K H h * kernel ρ η v := by
  apply LinearMap.ext
  intro l
  apply LinearMap.ext
  intro a
  have e := (diagonalMap_equivariant ρ).1 h (pureTensor η l v) a
  rw [fst_apply,map_sum, LinearMap.sum_apply] at e
  rw [conv_apply]
  simp only [LinearMap.sum_apply,mul_apply_eq_comp,AlgHom.toLinearMap_apply]
  exact e

theorem covariant_right (η : Dual K U) (v : U) (h : H) :
    conv (secondCoeffs ρ η v) ((rightAction K H).toLinearMap.comp (antipode K)) h =
      rightAction K H (antipode K h) * kernel ρ η v := by
  apply LinearMap.ext
  intro l
  apply LinearMap.ext
  intro a
  have e := (diagonalMap_equivariant ρ).2 (antipode K h) (pureTensor η l v) a
  change diagonalMap ρ (pairAction (onSecond (Dual K U) (rightAction K H)) ρ
      (comul (antipode K h)) ((η ⊗ₜ[K] l) ⊗ₜ[K] v)) a = _ at e
  rw [antipode_comul] at e
  simp only [map_sum,LinearMap.sum_apply,pairAction_tmul] at e
  rw [conv_apply]
  simp only [LinearMap.sum_apply,mul_apply_eq_comp,LinearMap.comp_apply,AlgHom.toLinearMap_apply]
  rw [← show diagonalMap ρ (pureTensor η l v) (a * antipode K h) =
      rightAction K H (antipode K h) (kernel ρ η v l) a from rfl, ← e]
  refine Finset.sum_congr rfl fun j _ => ?_
  let b := antipode K ((ℛ K h).right j)
  change _ = diagonalMap ρ ((((rightAction K H b).lTensor (Dual K U)) (η ⊗ₜ[K] l))
      ⊗ₜ[K] _) a
  rw [LinearMap.lTensor_tmul]
  rfl

theorem trace_left (hs : Function.Involutive (antipode K (A := H)))
    (η : Dual K U) (v : U) (h : H) :
    invariantTrace ρ (dualAction K H ρ h η) v =
      counit (R := K) h * invariantTrace ρ η v := by
  exact trace_left_general (firstCoeffs ρ η v) (leftAction K H) (kernel ρ η v)
    hs (covariant_left ρ η v) h

theorem trace_right (hs : Function.Involutive (antipode K (A := H)))
    (η : Dual K U) (v : U) (h : H) :
    invariantTrace ρ η (ρ h v) =
      counit (R := K) h * invariantTrace ρ η v := by
  have z := trace_right_general (secondCoeffs ρ η v) (rightAction K H) (kernel ρ η v)
    hs (covariant_right ρ η v) (antipode K h)
  change invariantTrace ρ η (ρ (antipode K (antipode K h)) v) = _ at z
  rw [hs h, counit_antipode] at z
  exact z

@[expose] def firstFunctional (v : U) : Dual K (Dual K U) :=
  (LinearMap.trace K (Dual K H)).comp
    ({ toFun := fun η => kernel ρ η v
       map_add' := by
        intro η ξ
        ext l h
        simp only [kernel_apply,pureTensor,TensorProduct.add_tmul,map_add,LinearMap.add_apply]
       map_smul' := by
        intro c η
        ext l h
        simp only [kernel_apply,pureTensor,← TensorProduct.smul_tmul',map_smul,
          LinearMap.smul_apply,RingHom.id_apply] } : Dual K U →ₗ[K] End K (Dual K H))

@[expose] def secondFunctional (η : Dual K U) : Dual K U :=
  (LinearMap.trace K (Dual K H)).comp
    ({ toFun := fun v => kernel ρ η v
       map_add' := by
        intro u v
        ext l h
        simp only [kernel_apply,pureTensor,TensorProduct.tmul_add,map_add,LinearMap.add_apply]
       map_smul' := by
        intro c v
        ext l h
        simp only [kernel_apply,pureTensor,TensorProduct.tmul_smul,map_smul,
          LinearMap.smul_apply,RingHom.id_apply] } : U →ₗ[K] End K (Dual K H))

end LeanK6.TraceBounds.Diagonal

end

/-!
# Separate invariance identities for V* ⊗ V

The bivector u and covector x use the factor order of §7.2, including the reversal of
the evaluation pairing.
-/

noncomputable section
namespace LeanK6.TraceBounds.Diagonal

open Module Coalgebra HopfAlgebra TensorProduct LeanK6.RegularTrace

variable {K H V : Type*} [Field K] [Ring H] [HopfAlgebra K H] [AddCommGroup V] [Module K V]

abbrev Word (K V : Type*) [Field K] [AddCommGroup V] [Module K V] := Dual K V ⊗[K] V

local instance wordGroup : AddCommGroup (Word K V) := TensorProduct.addCommGroup

variable (ρ : H →ₐ[K] End K V)

@[expose] def wordAction : H →ₐ[K] End K (Word K V) :=
  (pairAction (dualAction K H ρ) ρ).comp (Bialgebra.comulAlgHom K H)

theorem word_apply (h : H) (η : Dual K V) (v : V) :
    wordAction ρ h (η ⊗ₜ[K] v) =
    ∑ j ∈ (ℛ K h).index, (dualAction K H ρ ((ℛ K h).left j) η) ⊗ₜ[K] (ρ ((ℛ K h).right j) v) := by
  change pairAction (dualAction K H ρ) ρ (comul h) _ = _
  rw [← (ℛ K h).eq]
  simp only [map_sum, LinearMap.sum_apply, pairAction_tmul]

/-- The separate-action criterion specialized to a covector on the word. -/
theorem move (hs : Function.Involutive (antipode K (A := H))) (f : Dual K (Word K V))
    (hf : ∀ h z, f (wordAction ρ h z) = counit (R := K) h * f z)
    (a : H) (η : Dual K V) (v : V) :
    f ((η.comp (ρ a)) ⊗ₜ[K] v) = f (η ⊗ₜ[K] (ρ a v)) := by
  let A := onFirst V (dualAction K H ρ)
  let B := onSecond (Dual K V) ρ
  have hinv : Invariant A B f := by
    intro h z
    rw [← hf]
    congr 1
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul x y =>
      rw [word_apply, ← (ℛ K h).eq]
      simp only [map_sum,LinearMap.sum_apply,both_tmul]
      exact Finset.sum_congr rfl fun i _ => by
        change (dualAction K H ρ ((ℛ K h).left i)).rTensor V
          ((ρ ((ℛ K h).right i)).lTensor (Dual K V) (x ⊗ₜ[K] y)) = _
        rw [LinearMap.lTensor_tmul,LinearMap.rTensor_tmul]
  have e := (invariant_iff _ _ _).mp hinv (antipode K a) (η ⊗ₜ[K] v)
  rw [hs a] at e
  change f ((dualAction K H ρ (antipode K a)).rTensor V (η ⊗ₜ[K] v)) =
    f ((ρ a).lTensor (Dual K V) (η ⊗ₜ[K] v)) at e
  rw [LinearMap.rTensor_tmul,LinearMap.lTensor_tmul] at e
  change f ((η.comp (ρ (antipode K (antipode K a)))) ⊗ₜ[K] v) = _ at e
  rwa [hs a] at e

/-- Pairing (η,v) with (ξ,w) gives ξ(v)η(w). -/
@[expose] def swapPair : Word K V →ₗ[K] Dual K (Word K V) :=
  (TensorProduct.dualDistrib K (Dual K V) V).comp
    ((TensorProduct.map (Module.Dual.eval K V) (LinearMap.id (M := Dual K V))).comp
      (TensorProduct.comm K _ _).toLinearMap)

theorem swap_apply (η ξ : Dual K V) (v y : V) :
    swapPair (η ⊗ₜ[K] v) (ξ ⊗ₜ[K] y) = ξ v * η y := by
  simp only [swapPair,LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.comm_tmul, TensorProduct.map_tmul,TensorProduct.dualDistrib_apply,
    LinearMap.id_apply, Module.Dual.eval_apply]

theorem swap_action (hs : Function.Involutive (antipode K (A := H)))
    (h : H) (z : Word K V) :
    swapPair (wordAction ρ h z) = dualAction K H (wordAction ρ) h (swapPair z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul η v =>
    apply TensorProduct.ext
    apply LinearMap.ext
    intro ξ
    apply LinearMap.ext
    intro y
    change swapPair (wordAction ρ h (η ⊗ₜ[K] v)) (ξ ⊗ₜ[K] y) =
      swapPair (η ⊗ₜ[K] v) (pairAction (dualAction K H ρ) ρ (comul (antipode K h))
        (ξ ⊗ₜ[K] y))
    rw [word_apply,antipode_comul]
    simp only [map_sum,LinearMap.sum_apply,swap_apply,pairAction_tmul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = ξ (ρ (antipode K (antipode K ((ℛ K h).right j))) v) * _
    rw [hs _]
    rfl

@[expose] def tested (z t : Word K V) : K :=
  invariantTrace (wordAction ρ) (swapPair z) t

theorem move_left (hs : Function.Involutive (antipode K (A := H)))
    (a : H) (η : Dual K V) (v : V) (t : Word K V) :
    tested ρ ((η.comp (ρ a)) ⊗ₜ[K] v) t = tested ρ (η ⊗ₜ[K] (ρ a v)) t := by
  apply move ρ hs ((firstFunctional (wordAction ρ) t).comp swapPair) _ a η v
  intro h z
  rw [LinearMap.comp_apply,swap_action ρ hs]
  exact trace_left (wordAction ρ) hs _ _ _

theorem move_right (hs : Function.Involutive (antipode K (A := H)))
    (a : H) (ξ : Dual K V) (y : V) (z : Word K V) :
    tested ρ z ((ξ.comp (ρ a)) ⊗ₜ[K] y) = tested ρ z (ξ ⊗ₜ[K] (ρ a y)) :=
  move ρ hs (secondFunctional (wordAction ρ) (swapPair z))
    (fun h t => trace_right (wordAction ρ) hs (swapPair z) t h) a ξ y

end LeanK6.TraceBounds.Diagonal
