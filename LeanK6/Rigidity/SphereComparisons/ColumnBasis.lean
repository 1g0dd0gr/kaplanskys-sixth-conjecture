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

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Basis.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

/-! §5.1. Restriction of coefficientwise scalar extension to a split
idempotent. Independence is detected by extending the coordinate forms
of the summand along its retraction. -/
noncomputable section
open Module
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators

variable {k K : Type*} [Field k] [Field K] {σ : k →+* K}
  {X X' M M' : Type*} [AddCommGroup X] [AddCommGroup X'] [AddCommGroup M] [AddCommGroup M']
  [Module k X] [Module K X'] [Module k M] [Module K M']
  {I L : Type*} [Fintype I] [Fintype L]
  (b : Basis I k X) (b' : Basis I K X')
  (F : X →ₛₗ[σ] X') (hb : ∀ i, F (b i) = b' i)

include hb in
theorem coefficient_change (u : X →ₗ[k] k) (x : X) :
    b'.constr K (fun i => σ (u (b i))) (F x) = σ (u x) := by
  rw [← b.sum_repr x]
  simp only [map_sum, LinearMap.map_smulₛₗ, hb, map_smul, Basis.constr_basis,
    smul_eq_mul, map_mul]

variable (a : M →ₗ[k] X) (r : X →ₗ[k] M) (a' : M' →ₗ[K] X') (r' : X' →ₗ[K] M')
  (ha : Function.LeftInverse r a) (ha' : Function.LeftInverse r' a')
  (h : ∀ x, F (a (r x)) = a' (r' (F x)))

def transportViaRetraction := r'.comp (F.comp a)

include ha h in
theorem transportViaRetraction_map (z : M) :
    a' (transportViaRetraction F a r' z) = F (a z) :=
  (h (a z)).symm.trans (congrArg (fun y => F (a y)) (ha z))

include ha' h in
theorem transportViaRetraction_surj (x : X) :
    transportViaRetraction F a r' (r x) = r' (F x) :=
  (congrArg r' (h x)).trans (ha' _)

include hb ha ha' h in
theorem column_basis (c : Basis L k M) :
    ∃ c' : Basis L K M', ∀ i, transportViaRetraction F a r' (c i) = c' i := by
  classical
  let G := transportViaRetraction F a r'
  have independent : LinearIndependent K (fun i => G (c i)) := by
    rw [linearIndependent_iff']
    intro s d hd i hi
    let η := (c.coord i).comp r
    let ell : M' →ₗ[K] K := (b'.constr K (fun j => σ (η (b j)))).comp a'
    have hell (j : L) : ell (G (c j)) = if j = i then 1 else 0 := by
      change b'.constr K (fun l => σ (η (b l))) (a' (transportViaRetraction F a r' (c j))) = _
      rw [transportViaRetraction_map F a r a' r' ha h, coefficient_change b b' F hb]
      change σ (c.repr (r (a (c j))) i) = _
      rw [ha, Basis.repr_self_apply]
      split <;> simp
    have ht := congrArg ell hd
    simp only [map_sum, map_smul, hell, map_zero, smul_eq_mul] at ht
    simpa [hi] using ht
  have spanning : ⊤ ≤ Submodule.span K (Set.range (fun i => G (c i))) := by
    intro y _
    rw [← ha' y, ← b'.sum_repr (a' y), map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul, ← hb j, ← transportViaRetraction_surj F a r a' r' ha' h]
    apply Submodule.smul_mem
    rw [← c.sum_repr (r (b j)), map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [LinearMap.map_smulₛₗ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨Basis.mk independent spanning, fun i => (Basis.mk_apply independent spanning i).symm⟩

include hb in
theorem matrix_change [DecidableEq I] (u : Module.End k X) (v : Module.End K X')
    (comm : ∀ x, F (u x) = v (F x)) :
    (LinearMap.toMatrix b b u).map σ = LinearMap.toMatrix b' b' v := by
  classical
  have r (x : X) (i : I) : b'.repr (F x) i = σ (b.repr x i) := by
    change b'.coord i (F x) = _
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, LinearMap.map_smulₛₗ, hb, map_smul, smul_eq_mul]
    simp [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  ext i j
  rw [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, ← r, comm, hb]

end LeanK6.ColoredSpheres.Braid.RibbonOperators
end
