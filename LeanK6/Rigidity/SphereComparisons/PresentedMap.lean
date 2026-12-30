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

public import LeanK6.Rigidity.SphereComparisons.InputExtension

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

section TransportPair
variable [Algebra k K]
variable {B C : Type*} [Ring B] [Algebra k B] [Ring C] [Algebra K C]
variable {x : Slot ι → k}

def restrictAlgebra (k K C : Type*) [Field k] [Field K] [Algebra k K] [Ring C]
    [Algebra K C] : Algebra k C :=
  ((algebraMap K C).comp (algebraMap k K)).toAlgebra'
    (fun r z => Algebra.commutes (algebraMap k K r) z)

theorem restrict_tower (k K C : Type*) [Field k] [Field K] [Algebra k K] [Ring C] [Algebra K C] :
    letI := restrictAlgebra k K C
    IsScalarTower k K C := by
  letI := restrictAlgebra k K C
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem scalar_eq [Algebra k C] [IsScalarTower k K C] (r : k) (z : C) :
    (algebraMap k K r) • z = r • z := IsScalarTower.algebraMap_smul K r z

theorem nat_scalar_eq [Algebra k C] [IsScalarTower k K C] (n : ℕ) (z : C) :
    (n : K) • z = (n : k) • z := by
  rw [← map_natCast (algebraMap k K), scalar_eq]

def restrictPair [Algebra k C] [IsScalarTower k K C]
    (P : Pair t (algebraMap k K ∘ x) C) : Pair t x C where
  R := P.R
  A := P.A
  unit := by simpa only [nat_scalar_eq (k:=k) (K:=K)] using P.unit
  mul i j := by
    simpa only [nat_scalar_eq (k:=k) (K:=K)] using P.mul i j
  counital := by
    have e (i : ι) : GroundField.counit (algebraMap k K ∘ x) i =
        algebraMap k K (GroundField.counit x i) := rfl
    simpa only [e, scalar_eq (k:=k) (K:=K)] using P.counital
  co i j := by
    have e (a : ι) : GroundField.comul (algebraMap k K ∘ x) a i j =
        algebraMap k K (GroundField.comul x a i j) := rfl
    simpa only [e, scalar_eq (k:=k) (K:=K)] using P.co i j
  mixed h r := by
    have e (a c : ι) : GroundField.comul (algebraMap k K ∘ x) h a c =
        algebraMap k K (GroundField.comul x h a c) := rfl
    simpa only [e, ← map_natCast (algebraMap k K), ← map_mul (algebraMap k K), scalar_eq (k:=k) (K:=K)] using P.mixed h r

def mapPair (f : B →+* C) (hf : ∀ r : k, ∀ z : B, f (r • z) = (algebraMap k K r) • f z)
    (P : Pair t x B) : Pair t (algebraMap k K ∘ x) C where
  R := f ∘ P.R
  A := f ∘ P.A
  unit := by simpa only [Function.comp_apply,map_sum,hf,map_natCast,map_one] using congrArg f P.unit
  mul i j := by simpa only [Function.comp_apply,map_sum,hf,map_natCast,map_mul] using congrArg f (P.mul i j)
  counital := by
    simpa only [GroundField.counit,Function.comp_apply,map_sum,hf,map_one] using congrArg f P.counital
  co i j := by
    simpa only [GroundField.comul,Function.comp_apply,map_sum,hf,map_mul] using congrArg f (P.co i j)
  mixed h r := by
    simpa only [GroundField.comul,Function.comp_apply,map_sum,hf,map_mul,map_natCast] using congrArg f (P.mixed h r)

def forwardAlg :
    letI := restrictAlgebra k K (Presented t (algebraMap k K ∘ x))
    Presented t x →ₐ[k] Presented t (algebraMap k K ∘ x) := by
  letI := restrictAlgebra k K (Presented t (algebraMap k K ∘ x))
  letI := restrict_tower k K (Presented t (algebraMap k K ∘ x))
  exact (restrictPair (universal t (algebraMap k K ∘ x))).lift

def forwardRing {x : Slot ι → k} : Presented t x →+* Presented t (algebraMap k K ∘ x) :=
  by
  letI := restrictAlgebra k K (Presented t (algebraMap k K ∘ x))
  exact (forwardAlg (k:=k) (K:=K) (t:=t) (x:=x)).toRingHom

@[simp] theorem forwardR (i : ι) :
    forwardRing (K:=K) (genR t x i) = genR t (algebraMap k K ∘ x) i := by
  letI := restrictAlgebra k K (Presented t (algebraMap k K ∘ x))
  letI := restrict_tower k K (Presented t (algebraMap k K ∘ x))
  exact (restrictPair (universal t (algebraMap k K ∘ x))).liftR i

@[simp] theorem forwardA (i : ι) :
    forwardRing (K:=K) (genA t x i) = genA t (algebraMap k K ∘ x) i := by
  letI := restrictAlgebra k K (Presented t (algebraMap k K ∘ x))
  letI := restrict_tower k K (Presented t (algebraMap k K ∘ x))
  exact (restrictPair (universal t (algebraMap k K ∘ x))).liftA i

@[simp] theorem forwardScalar (r : k) :
    forwardRing (t:=t) (x:=x) (algebraMap k (Presented t x) r) =
      algebraMap K (Presented t (algebraMap k K ∘ x)) (algebraMap k K r) :=
  by
    letI := restrictAlgebra k K (Presented t (algebraMap k K ∘ x))
    exact (forwardAlg (k:=k) (K:=K) (t:=t) (x:=x)).commutes r

def forward {x : Slot ι → k} :
    Presented t x →ₛₗ[algebraMap k K] Presented t (algebraMap k K ∘ x) where
  toFun := forwardRing
  map_add' := map_add forwardRing
  map_smul' r z := by
    change forwardRing (r • z) = _
    rw [Algebra.smul_def,map_mul,forwardScalar,Algebra.smul_def]

@[simp] theorem forward_apply (z : Presented t x) : forward (K:=K) z = forwardRing z := rfl

end TransportPair

end LeanK6.ColoredSpheres.Braid.BuildDouble.OrdinaryChange
end
