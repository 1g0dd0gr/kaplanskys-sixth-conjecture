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

public import LeanK6.Rigidity.SphereComparisons.PresentedMap
public import Mathlib.Algebra.Ring.Pi

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5400

noncomputable section
namespace LeanK6.ColoredSpheres.Braid.BuildDouble.OrdinaryChange
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.TraceBounds
open Module Coalgebra HopfAlgebra
open scoped TensorProduct Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 200000
variable {k K H ι : Type} [Field k] [Field K] [Ring H] [HopfAlgebra k H]
    [Fintype ι] [DecidableEq ι] {t : Table ι}
variable (σ : k →+* K) (a : Basis ι k H) (ha : Fits a t)

section Split
variable [Algebra k K] {x : Slot ι → k} {n : ℕ} {d : Fin n → ℕ}

def splitMap (σ : k →+* K) : SplitAlg k d →+* SplitAlg K d :=
  RingHom.pi fun i => σ.mapMatrix.comp (Pi.evalRingHom _ i)

@[simp] theorem splitMap_entry (σ : k →+* K) (z : SplitAlg k d) (i : Fin n)
    (r s : Fin (d i)) : splitMap σ z i r s = σ (z i r s) := rfl

theorem splitMap_scalar (σ : k →+* K) (c : k) :
    splitMap (d:=d) σ (algebraMap k (SplitAlg k d) c) =
      algebraMap K (SplitAlg K d) (σ c) := by
  ext i r s
  change σ (algebraMap k (Matrix (Fin (d i)) (Fin (d i)) k) c r s) =
    algebraMap K (Matrix (Fin (d i)) (Fin (d i)) K) (σ c) r s
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  by_cases h : r = s <;> simp [Matrix.smul_apply, h]

theorem splitMap_smul (r : k) (z : SplitAlg k d) :
    splitMap (algebraMap k K) (r • z) = (algebraMap k K r) • splitMap (algebraMap k K) z := by
  rw [Algebra.smul_def,map_mul,splitMap_scalar,Algebra.smul_def]

def splitForward (e : Presented t x ≃ₐ[k] SplitAlg k d) :
    Presented t (algebraMap k K ∘ x) →ₐ[K] SplitAlg K d :=
  (mapPair ((splitMap (algebraMap k K)).comp e.toRingHom)
    (fun r z => by
      change splitMap (algebraMap k K) (e (r • z)) = _ • splitMap (algebraMap k K) (e z)
      rw [map_smul]
      exact splitMap_smul (K:=K) r (e z)) (universal t x)).lift

theorem splitForward_match (e : Presented t x ≃ₐ[k] SplitAlg k d) (z : Presented t x) :
    splitForward (K:=K) e (forward (K:=K) z) = splitMap (algebraMap k K) (e z) := by
  change splitForward (K:=K) e (forwardRing z) = _
  refine LeanK6.Power.Half.Double.induction (p := fun z =>
    splitForward (K:=K) e (forwardRing z) = splitMap (algebraMap k K) (e z)) ?_ ?_ ?_ ?_ ?_ z
  · intro r
    rw [forwardScalar,AlgHom.commutes,AlgEquiv.commutes,splitMap_scalar]
  · intro i
    rw [forwardR]
    exact (mapPair ((splitMap (algebraMap k K)).comp e.toRingHom)
      (fun r z => by
      change splitMap (algebraMap k K) (e (r • z)) = _ • splitMap (algebraMap k K) (e z)
      rw [map_smul]
      exact splitMap_smul (K:=K) r (e z)) (universal t x)).liftR i
  · intro i
    rw [forwardA]
    exact (mapPair ((splitMap (algebraMap k K)).comp e.toRingHom)
      (fun r z => by
      change splitMap (algebraMap k K) (e (r • z)) = _ • splitMap (algebraMap k K) (e z)
      rw [map_smul]
      exact splitMap_smul (K:=K) r (e z)) (universal t x)).liftA i
  · intro y z hy hz
    rw [map_mul,map_mul,hy,hz,map_mul,map_mul]
  · intro y z hy hz
    rw [map_add,map_add,hy,hz,map_add,map_add]

theorem splitBasis_coord_eq {F B : Type*} [Field F] [Ring B] [Algebra F B]
    (e : B ≃ₐ[F] SplitAlg F d) (z : B) (i : BlockIx d) :
    (splitBasis e).repr z i = e z i.1 i.2.1 i.2.2 := by
  exact splitBasis_repr e z i

theorem splitMap_unitBasis (j : BlockIx d) :
    splitMap (d:=d) (algebraMap k K) (splitBasis (AlgEquiv.refl : SplitAlg k d ≃ₐ[k] _) j) =
      splitBasis (AlgEquiv.refl : SplitAlg K d ≃ₐ[K] _) j := by
  ext i r s
  rw [splitMap_entry]
  have h₁ := splitBasis_coord_eq (AlgEquiv.refl : SplitAlg k d ≃ₐ[k] _)
    (splitBasis (AlgEquiv.refl : SplitAlg k d ≃ₐ[k] _) j) (⟨i,r,s⟩ : BlockIx d)
  have h₂ := splitBasis_coord_eq (AlgEquiv.refl : SplitAlg K d ≃ₐ[K] _)
    (splitBasis (AlgEquiv.refl : SplitAlg K d ≃ₐ[K] _) j) (⟨i,r,s⟩ : BlockIx d)
  simp only [Basis.repr_self_apply] at h₁ h₂
  change (if j = ⟨i,r,s⟩ then 1 else 0) = _ at h₁ h₂
  change (algebraMap k K) ((splitBasis (AlgEquiv.refl : SplitAlg k d ≃ₐ[k] _)) j i r s) = _ 
  change (if j = ⟨i,r,s⟩ then 1 else 0) = (splitBasis (AlgEquiv.refl : SplitAlg k d ≃ₐ[k] _)) j i r s at h₁
  change (if j = ⟨i,r,s⟩ then 1 else 0) = (splitBasis (AlgEquiv.refl : SplitAlg K d ≃ₐ[K] _)) j i r s at h₂
  rw [←h₁,←h₂]
  split <;> simp

theorem splitForward_surj (e : Presented t x ≃ₐ[k] SplitAlg k d) :
    Function.Surjective (splitForward (K:=K) e) := by
  let c : Basis (BlockIx d) K (SplitAlg K d) := splitBasis AlgEquiv.refl
  let f := (splitForward (K:=K) e).toLinearMap
  refine LinearMap.range_eq_top.mp (show LinearMap.range f = ⊤ from ?_)
  apply top_unique
  rw [← c.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  let w : SplitAlg k d := splitBasis AlgEquiv.refl i
  refine ⟨forward (K:=K) (e.symm w),?_⟩
  change splitForward (K:=K) e (forward (K:=K) (e.symm w)) = c i
  rw [splitForward_match,e.apply_symm_apply]
  exact splitMap_unitBasis i

end Split

section Alignment
variable [Algebra k K] {H' : Type} [Ring H'] [HopfAlgebra K H']
  {n : ℕ} {d : Fin n → ℕ}
  (a : Basis ι k H) (a' : Basis ι K H')
  (h : read a' = algebraMap k K ∘ read a)

def changeCast {x y : Slot ι → K} (e : x = y) :
    Presented t x ≃ₐ[K] Presented t y := by subst y; exact AlgEquiv.refl

@[simp] theorem changeCast_inverse {x y : Slot ι → K} (e : x = y) (z : Presented t y) :
    changeCast e (changeCast e.symm z) = z := by subst y; rfl

@[simp] theorem changeCast_genR {x y : Slot ι → K} (e : x = y) (i : ι) :
    changeCast e (genR t x i) = genR t y i := by subst y; rfl

@[simp] theorem changeCast_genA {x y : Slot ι → K} (e : x = y) (i : ι) :
    changeCast e (genA t x i) = genA t y i := by subst y; rfl

def modelRing : Presented t (read a) →+* Presented t (read a') :=
  (changeCast h.symm).toRingHom.comp forwardRing

def modelMap : Presented t (read a) →ₛₗ[algebraMap k K] Presented t (read a') :=
  (changeCast h.symm).toLinearEquiv.toLinearMap.comp forward

@[simp] theorem modelMap_apply (z : Presented t (read a)) :
    modelMap a a' h z = modelRing a a' h z := rfl

@[simp] theorem modelRing_genR (i : ι) :
    modelRing a a' h (genR t (read a) i) = genR t (read a') i := by
  change changeCast h.symm (forwardRing (genR t (read a) i)) = _
  rw [forwardR, changeCast_genR]

@[simp] theorem modelRing_genA (i : ι) :
    modelRing a a' h (genA t (read a) i) = genA t (read a') i := by
  change changeCast h.symm (forwardRing (genA t (read a) i)) = _
  rw [forwardA, changeCast_genA]

@[simp] theorem modelRing_scalar (r : k) :
    modelRing a a' h (algebraMap k (Presented t (read a)) r) =
    algebraMap K (Presented t (read a')) (algebraMap k K r) := by
  change changeCast h.symm (forwardRing (algebraMap k (Presented t (read a)) r)) = _
  rw [forwardScalar, AlgEquiv.commutes]

def modelSplitAlg (e : Presented t (read a) ≃ₐ[k] SplitAlg k d) :
    Presented t (read a') →ₐ[K] SplitAlg K d :=
  (splitForward e).comp (changeCast h).toAlgHom

theorem modelSplitAlg_surj (e : Presented t (read a) ≃ₐ[k] SplitAlg k d) :
    Function.Surjective (modelSplitAlg a a' h e) :=
  (splitForward_surj e).comp (changeCast h).surjective

def modelSplit (h : read a' = algebraMap k K ∘ read a) (ha : Fits a t) (ha' : Fits a' t)
    (e : Presented t (read a) ≃ₐ[k] SplitAlg k d) :
    Presented t (read a') ≃ₐ[K] SplitAlg K d := by
  haveI := finite_presented ha'
  have hr : finrank K (Presented t (read a')) = finrank K (SplitAlg K d) := by
    rw [LeanK6.TraceBounds.External.size a' ha',
      finrank_split (AlgEquiv.refl : SplitAlg K d ≃ₐ[K] _),
      ← finrank_split e, LeanK6.TraceBounds.External.size a ha]
  refine AlgEquiv.ofBijective (modelSplitAlg a a' h e) ⟨?_, modelSplitAlg_surj a a' h e⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (modelSplitAlg a a' h e).toLinearMap) hr).mpr
    (modelSplitAlg_surj a a' h e)

theorem modelSplit_coord (ha : Fits a t) (ha' : Fits a' t)
    (e : Presented t (read a) ≃ₐ[k] SplitAlg k d) (z : Presented t (read a))
    (i : Fin n) (r s : Fin (d i)) :
    modelSplit a a' h ha ha' e (modelMap a a' h z) i r s =
      algebraMap k K (e z i r s) := by
  change splitForward e (changeCast h (changeCast h.symm (forward z))) i r s = _
  rw [changeCast_inverse,splitForward_match,splitMap_entry]

end Alignment

end LeanK6.ColoredSpheres.Braid.BuildDouble.OrdinaryChange
end
