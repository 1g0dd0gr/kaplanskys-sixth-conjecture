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

public import LeanK6.ColoredSpheres.BarComplex.Averaging
public import LeanK6.ColoredSpheres.BarComplex.Homology

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# Local Hochschild homology from the radical layer condition (§§3.3–3.4)

The local argument constructs a lift of a basis, a scalar projection, a
free module structure, and a separability section.
-/
noncomputable section
open Module Coalgebra HopfAlgebra
namespace LeanK6.ColoredSpheres
universe v
variable {k J F : Type*} {R B : Type v} [Field k] [CharZero k] [IsAlgClosed k]
  [Ring J] [HopfAlgebra k J] [IsSemisimpleRing J]
  [CommRing R] [IsLocalRing R] [Ring B] [Algebra k R] [Algebra k B]
  [Algebra R B] [IsScalarTower k R B] [Module.Finite R B]
  [Ring F] [Algebra k F] [Module.Finite k F] [Nontrivial F]

theorem localHHOfLayer
    (ρ : J →ₐ[k] Module.End k F) (hm : MultActionCompat ρ)
    (hs : Function.Involutive (antipode k (A := J))) (hl : RadicalLayer ρ)
    (τ : J →ₐ[k] Module.End k B) (hlinear : ∀ j (r : R) x, τ j (r • x) = r • τ j x)
    (hrinj : Function.Injective (algebraMap R B))
    (hscalars : ∀ x : B, (∀ h : J, τ h x = counit (R := k) h • x) →
      ∃ y : R, algebraMap R B y = x)
    (r : R →ₐ[k] k) (hr : ∀ x ∈ IsLocalRing.maximalIdeal R, r x = 0)
    (p : B →+* F) (hpsur : Function.Surjective p)
    (hp : ∀ (c : R) (x : B), p (c • x) = r c • p x)
    (hk : ∀ x, p x = 0 → x ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R B))
    (hcomm : ∀ j x, p (τ j x) = ρ j (p x)) (n : ℕ) :
    Function.Surjective (Bar.hhMap k R B n) := by
  obtain ⟨u,hu,hi⟩ := normalized_integral k J
  have inv (x : B) (h : J) : τ h (τ u x) = counit (R := k) h • τ u x := by
    rw [← mul_apply_eq_comp,← map_mul,hi,map_smul]
    rfl
  choose f hf using fun x => hscalars _ (inv x)
  let l : B →ₗ[R] R :=
    { toFun := f
      map_add' := by
        intro x y
        apply hrinj
        rw [hf,map_add,map_add,hf,hf]
      map_smul' := by
        intro c x
        apply hrinj
        rw [hf,hlinear,← hf,Algebra.smul_def,RingHom.id_apply,smul_eq_mul,map_mul] }
  have hproj (x : B) : r (l x) • (1:F) = ρ u (p x) := by
    have he := hp (l x) 1
    rw [Algebra.smul_def,mul_one,map_one,show algebraMap R B (l x) = τ u x from hf x,
      hcomm] at he
    exact he.symm
  have hrsur : Function.Surjective r := fun c => ⟨algebraMap k R c,r.commutes c⟩
  let b := Module.finBasis k F
  choose lift hlift using fun i => hpsur (b i)
  let e := Pi.basisFun R (Fin (Module.finrank k F))
  let q := e.constr R lift
  have hb (i) : p (q (e i)) = b i := by rw [show q (e i) = lift i from e.constr_basis R lift i,hlift]
  obtain ⟨bij,⟨s⟩⟩ := localFreeSplitOfLayer ρ hm hs hl u hu hi e q l r.toRingHom p b
    hr hp hb hrsur hk hproj
  exact Bar.hh_surj k (e.map (LinearEquiv.ofBijective q bij)) s n

end LeanK6.ColoredSpheres

