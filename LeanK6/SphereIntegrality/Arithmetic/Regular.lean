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

public import LeanK6.SphereIntegrality.Arithmetic.FieldMove

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
A single denominator clears the vector field on the whole coordinate ring of a reduced
irreducible affine base.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open TrivSqZeroExt IsLocalization
open scoped nonZeroDivisors
variable {F R : Type*} [Field F] [CommRing R] [IsDomain R]
    [CharZero R] [Algebra F R] [Algebra.FiniteType F R]

theorem regular (z : R) (hz : Transcendental F z) :
    ∃ d : R →+ R, (∀ a b, d (a*b) = d a * b + a * d b) ∧
       (∀ c : F, d (algebraMap F R c) = 0) ∧ d z ≠ 0 := by
  let K := FractionRing R
  let ι := algebraMap R K
  have inj : Function.Injective ι := IsFractionRing.injective R K
  have h : Transcendental F (ι z) := fun ht =>
    hz ((isAlgebraic_algHom_iff (IsScalarTower.toAlgHom F R K) inj).mp ht)
  obtain ⟨g,hg,base,hz'⟩ := move _ h
  let D (a : R) : K := snd (g (ι a))
  have add (a b : R) : D (a+b) = D a + D b := by
    simp only [D,map_add,snd_add]
  have mult (a b : R) : D (a*b) = D a * ι b + ι a * D b := by
    simp only [D,map_mul,snd_mul,hg,op_smul_eq_mul,smul_eq_mul,add_comm]
  have const (c : F) : D (algebraMap F R c) = 0 := by
    dsimp only [D,ι]
    rw [← IsScalarTower.algebraMap_apply,base]
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R:=F) (A:=R)
  obtain ⟨m,hm⟩ := exist_integer_multiples R⁰ s D
  let v (a : R) := (m.val : R) • (D a)
  have vadd (a b : R) : v (a+b) = v a + v b := by
    simp only [v,add,smul_add]
  have vmul (a b : R) : v (a*b) = v a * ι b + ι a * v b := by
    simp only [v,mult,Algebra.smul_def,mul_add,mul_assoc]
    congr 1
    exact mul_left_comm _ _ _
  have vconst (c : F) : v (algebraMap F R c) = 0 := by simp [v,const]
  have ev (a : R) : ∃ b : R, ι b = v a := by
    have ha : a ∈ Algebra.adjoin F (s : Set R) := by rw [hs]; trivial
    change IsInteger R (v a)
    induction ha using Algebra.adjoin_induction with
    | mem a h => exact hm a h
    | algebraMap c => rw [vconst]; exact ⟨0,map_zero _⟩
    | add a b _ _ ha hb => rw [vadd]; exact isInteger_add ha hb
    | mul a b _ _ ha hb =>
      rw [vmul]
      exact isInteger_add (isInteger_mul ha ⟨b,rfl⟩) (isInteger_mul ⟨a,rfl⟩ hb)
  choose f hf using ev
  let d : R →+ R := {
    toFun := f
    map_zero' := inj (by rw [hf,map_zero]; simp [v,D])
    map_add' := fun a b => inj (by rw [hf,map_add,hf,hf,vadd]) }
  refine ⟨d,?_,?_,?_⟩
  · intro a b
    change f (a*b) = f a*b+a*f b
    exact inj (by rw [hf,vmul,map_add,map_mul,map_mul,hf,hf])
  · intro c
    exact inj ((hf _).trans ((vconst c).trans (map_zero ι).symm))
  · intro h0
    change f z = 0 at h0
    have e := hf z
    dsimp only [v,D] at e
    rw [h0,map_zero,hz',Algebra.smul_def,mul_one] at e
    exact nonZeroDivisors.ne_zero m.property (inj (e.symm.trans (map_zero ι).symm))

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
