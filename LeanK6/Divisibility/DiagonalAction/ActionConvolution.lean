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
public import LeanK6.Divisibility.DiagonalAction.ActionRestriction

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

variable {V W U Z : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype Z]
    [DecidableEq V] [DecidableEq W] [DecidableEq U] [DecidableEq Z]

abbrev Family (K H V : Type) [Field K] [Ring H] [HopfAlgebra K H] := H →ₗ[K] Matrix V V K

def dst (W : Type) [Fintype W] [DecidableEq W] :
    Matrix V V K →ₐ[K] Matrix (V × W) (V × W) K :=
  AlgHom.ofLinearMap ((Matrix.kroneckerBilinear (R:=K)).flip 1)
    (show (1 : Matrix V V K) ⊗ₖ (1 : Matrix W W K) = 1 from Matrix.one_kronecker_one) (fun a c => by
      change (a*c) ⊗ₖ (1 : Matrix W W K) = (a ⊗ₖ _) * (c ⊗ₖ _)
      rw [← Matrix.mul_kronecker_mul,Matrix.one_mul])

def src (V : Type) [Fintype V] [DecidableEq V] :
    Matrix W W K →ₐ[K] Matrix (V × W) (V × W) K :=
  AlgHom.ofLinearMap (Matrix.kroneckerBilinear (R:=K) 1) Matrix.one_kronecker_one
    (fun a c => by
      change (1 : Matrix V V K) ⊗ₖ (a*c) = (_ ⊗ₖ a) * (_ ⊗ₖ c)
      rw [← Matrix.mul_kronecker_mul,Matrix.one_mul])

def onFst (W : Type) [Fintype W] [DecidableEq W] (P : Family K H V) :
    Family K H (V × W) := (dst W).toLinearMap.comp P

def onSnd (V : Type) [Fintype V] [DecidableEq V] (P : Family K H W) :
    Family K H (V × W) := (src V).toLinearMap.comp P

theorem onFst_apply (P : Family K H V) (x : H) :
    onFst W P x = P x ⊗ₖ (1 : Matrix W W K) := rfl

theorem onSnd_apply (Q : Family K H W) (x : H) :
    onSnd V Q x = (1 : Matrix V V K) ⊗ₖ Q x := rfl

theorem onFst_conv (P Q : Family K H V) :
    onFst W (conv P Q) = conv (onFst W P) (onFst W Q) := by
  apply LinearMap.ext
  intro x
  simp only [onFst,LinearMap.comp_apply,AlgHom.toLinearMap_apply,conv_apply,map_sum,map_mul]

theorem onSnd_conv (P Q : Family K H W) :
    onSnd V (conv P Q) = conv (onSnd V P) (onSnd V Q) := by
  apply LinearMap.ext
  intro x
  simp only [onSnd,LinearMap.comp_apply,AlgHom.toLinearMap_apply,conv_apply,map_sum,map_mul]

theorem pair_conv (P : H →ₐ[K] Matrix V V K) (Q : H →ₐ[K] Matrix W W K) :
    (Rep.pair P Q).toLinearMap = conv (onFst W P.toLinearMap) (onSnd V Q.toLinearMap) := by
  apply LinearMap.ext
  intro x
  rw [AlgHom.toLinearMap_apply,Rep.pair_apply P Q (Coalgebra.Repr.arbitrary K x),conv_apply]
  simp only [onFst_apply,onSnd_apply,AlgHom.toLinearMap_apply,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

theorem reversePair_conv (P : H →ₐ[K] Matrix V V K) (Q : H →ₐ[K] Matrix W W K) :
    (reversePair P Q).toLinearMap = conv (onSnd V Q.toLinearMap) (onFst W P.toLinearMap) := by
  apply LinearMap.ext
  intro x
  rw [AlgHom.toLinearMap_apply,reversePair_apply P Q (Coalgebra.Repr.arbitrary K x),conv_apply]
  simp only [onFst_apply,onSnd_apply,AlgHom.toLinearMap_apply,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

def Carries (P : Family K H V) (Q : Family K H W) (f : Matrix W V K) : Prop :=
  ∀ h, Q h * f = f * P h

variable {P P' : Family K H V} {Q Q' : Family K H W} {f : Matrix W V K}

theorem Carries.mul (h : Carries P Q f) (k : Carries P' Q' f) :
    Carries (conv P P') (conv Q Q') f := by
  intro x
  rw [conv_apply,conv_apply,Matrix.sum_mul,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_assoc,k,← Matrix.mul_assoc (Q _),h,Matrix.mul_assoc]

theorem Carries.fst (h : Carries P Q f) (g : Matrix Z U K) :
    Carries (onFst U P) (onFst Z Q) (f ⊗ₖ g) := by
  intro x
  rw [onFst_apply,onFst_apply,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,h]

theorem Carries.snd (h : Carries P Q f) (g : Matrix Z U K) :
    Carries (onSnd U P) (onSnd Z Q) (g ⊗ₖ f) := by
  intro x
  rw [onSnd_apply,onSnd_apply,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,h]

theorem onFst_unit : onFst W (convUnit : Family K H V) = convUnit := by
  apply LinearMap.ext
  intro x
  change dst W (algebraMap K (Matrix V V K) (Coalgebra.counit x)) =
    algebraMap K (Matrix (V × W) (V × W) K) (Coalgebra.counit x)
  rw [AlgHom.commutes]

theorem onSnd_unit : onSnd V (convUnit : Family K H W) = convUnit := by
  apply LinearMap.ext
  intro x
  change src V (algebraMap K (Matrix W W K) (Coalgebra.counit x)) =
    algebraMap K (Matrix (V × W) (V × W) K) (Coalgebra.counit x)
  rw [AlgHom.commutes]

theorem unit_conv : (Rep.unit K H).toLinearMap = convUnit := rfl

def joined (A B : H →ₐ[K] Matrix V V K) (h : ∀ a c, Commute (A a) (B c)) :
    H →ₐ[K] Matrix V V K :=
  (Algebra.TensorProduct.lift A B h).comp (Bialgebra.comulAlgHom K H)

theorem joined_conv (A B : H →ₐ[K] Matrix V V K) (h : ∀ a c, Commute (A a) (B c)) :
    (joined A B h).toLinearMap = conv A.toLinearMap B.toLinearMap := by
  apply LinearMap.ext
  intro x
  change Algebra.TensorProduct.lift A B h (Coalgebra.comul x) = _
  rw [← (Coalgebra.Repr.arbitrary K x).eq,map_sum,conv_apply]
  exact Finset.sum_congr rfl fun i _ => Algebra.TensorProduct.lift_tmul A B h _ _

def sandwich (A B : H →ₐ[K] Matrix V V K) (h : ∀ a c, Commute (A a) (B c))
    (P : H →ₐ[K] Matrix W W K) : H →ₐ[K] Matrix (V × W) (V × W) K :=
  joined (Rep.pair A P) ((dst W).comp B) (by
    intro a c
    change Rep.pair A P a * (B c ⊗ₖ (1 : Matrix W W K)) =
      (B c ⊗ₖ (1 : Matrix W W K)) * Rep.pair A P a
    rw [Rep.pair_apply A P (Coalgebra.Repr.arbitrary K a),Matrix.sum_mul,Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,
      Matrix.mul_one,(h _ c).eq])

theorem sandwich_conv (A B : H →ₐ[K] Matrix V V K) (h : ∀ a c, Commute (A a) (B c))
    (P : H →ₐ[K] Matrix W W K) :
    (sandwich A B h P).toLinearMap =
      conv (conv (onFst W A.toLinearMap) (onSnd V P.toLinearMap)) (onFst W B.toLinearMap) := by
  rw [sandwich,joined_conv,pair_conv]
  rfl

end LeanK6.Divisibility.DiagonalAction
end
