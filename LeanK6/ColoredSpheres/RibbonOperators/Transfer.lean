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

public import LeanK6.ColoredSpheres.RibbonOperators.AtPoint
public import LeanK6.ColoredSpheres.RibbonOperators.AtKernel
public import LeanK6.ColoredSpheres.BarComplex.Radical
public import Mathlib.RingTheory.TensorProduct.Finite

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Surjectivity on localized HH from a semisimple residue algebra -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Stalk
universe u v w
variable {k : Type u} {R B : Type v} [Field k] [CommRing R] [Ring B] [Algebra k R] [Algebra k B]
  [Algebra R B] [IsScalarTower k R B] (m : Ideal R)
variable [m.IsMaximal] (r : R →ₐ[k] k) (hr : ∀ x, r x = 0 ↔ x ∈ m)
  (D : Type*) [CommRing D] [Algebra R D] [IsLocalization m.primeCompl D] [IsLocalRing D]
  [Algebra k D] [IsScalarTower k R D]

variable {F : Type*} [Ring F] [Algebra k F] [Module.Finite k F] [IsSemisimpleRing F]
  [CharZero k] [IsAlgClosed k] [Module.Finite R B] [IsNoetherianRing R] (q : B →ₐ[k] F)
  {Q : Type*} [AddCommGroup Q] [Module k Q] [Module.Finite k Q] (g : Q →ₗ[k] B)

/-- The map R' ⊗ Q → B' given by r ⊗ x ↦ r x. -/
def localGenerators : D ⊗[k] Q →ₗ[D] D ⊗[R] B :=
  LinearMap.liftBaseChange D (((TensorProduct.mk R D B 1).restrictScalars k).comp g)

theorem localGenerators_apply (a : D) (x : Q) :
    localGenerators (R:=R) D g (a ⊗ₜ[k] x) = a • ((1:D) ⊗ₜ[R] g x) := rfl

include hr in
/-- The generators induce an isomorphism of R'-modules R' ⊗ Q → B', and B'
is separable over R'. -/
theorem local_iso (ho : Function.Surjective q) (hq : ∀ a : R, ∀ x, q (a • x) = r a • q x)
    (hk : ∀ x, q x = 0 → x ∈ m • (⊤ : Submodule R B))
    (l : B →ₗ[R] R) (c : k) (hc : c ≠ 0) (hl : ∀ y, r (l y) = c * reg k F (q y))
    (hg : Function.Bijective (q.toLinearMap.comp g)) :
    Function.Bijective (localGenerators (R:=R) D g) ∧ Nonempty (SplitMul D (D ⊗[R] B)) := by
  obtain ⟨s,hs,hz,hsur⟩ := local_point m r hr D
  obtain ⟨p,hp,hsp⟩ := point_map r D q hq s hs
  let v := Module.finBasis k Q
  let b := v.map (LinearEquiv.ofBijective _ hg)
  let e := Algebra.TensorProduct.basis D v
  have hb (i) : p (localGenerators (R:=R) D g (e i)) = b i := by
    rw [Algebra.TensorProduct.basis_apply,localGenerators_apply,one_smul,hp,map_one,one_smul]
    rfl
  have ht := localLinear_trace r D q s p hp hs l c hl
  have hK := point_kernel m D q s p hp hsp hk
  exact localFreeSplitOfSemisimpleFiber k e (localGenerators (R:=R) D g) (localLinear D l) s p b
    hz hsp hb hsur hK ⟨c,hc,ht⟩

include hr D in
theorem transfer (ho : Function.Surjective q) (hq : ∀ a : R, ∀ x, q (a • x) = r a • q x)
    (hk : ∀ x, q x = 0 → x ∈ m • (⊤ : Submodule R B))
    (l : B →ₗ[R] R) (c : k) (hc : c ≠ 0) (hl : ∀ y, r (l y) = c * reg k F (q y))
    (hg : Function.Bijective (q.toLinearMap.comp g))
    (n : ℕ) : Function.Surjective (LocalizedModule.map m.primeCompl (Bar.centralMap k R B n)) := by
  obtain ⟨bij,⟨σ⟩⟩ := local_iso m r hr D q g ho hq hk l c hc hl hg
  let e := Algebra.TensorProduct.basis D (Module.finBasis k Q)
  let j : B →ₐ[R] D ⊗[R] B := Algebra.TensorProduct.includeRight
  letI : IsLocalizedModule m.primeCompl j.toLinearMap :=
    inferInstanceAs (IsLocalizedModule m.primeCompl (TensorProduct.mk R D B 1))
  exact Bar.localizedInsertion k m.primeCompl j (e.map (LinearEquiv.ofBijective _ bij)) σ n

end Stalk
end LeanK6.ColoredSpheres.Braid

