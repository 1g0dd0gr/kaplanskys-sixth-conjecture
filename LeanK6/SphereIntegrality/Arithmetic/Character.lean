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

public import LeanK6.SphereIntegrality.Arithmetic.Density

@[expose] public section

/-! # Recovering an intertwiner from the ordinary character

Transport a basis of group operators from the first representation to
the second. Equality of the characters says that this linear map
preserves all pairings with group operators, so it transports every group
element. Evaluating the images of rank-one operators at a well-chosen
vector gives a nonzero intertwiner. -/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
open Module Constituent.Extension Bridge.TraceMatrices
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 5500
set_option synthInstance.maxHeartbeats 130000

universe u
variable {K : Type*} [Field K] [IsAlgClosed K] {C : Type u} [Group C]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
    (θ τ : C →* End K V)

theorem same_character (a : Irreducible θ) (b : Irreducible τ)
    (e : ∀ g, LinearMap.trace K V (θ g) = LinearMap.trace K V (τ g)) :
    ∃ u : V ≃ₗ[K] V, ∀ g x, u (θ g x) = τ g (u x) := by
  obtain ⟨P⟩ := plate θ a
  obtain ⟨Q⟩ := plate τ b
  let T : End K V →ₗ[K] End K V := P.b.constr K fun i => τ (P.a i)
  have read (i : P.I) : T (P.b i) = τ (P.a i) := P.b.constr_basis K _ i
  let tr := LinearMap.trace K V
  have test (X : End K V) (g : C) : tr (T X * τ g) = tr (X * θ g) := by
    let F (A : End K V) := tr.comp (LinearMap.mulRight K A)
    have eq : (F (τ g)).comp T = F (θ g) := by
      apply P.b.ext
      intro i
      change tr (T (P.b i) * τ g) = tr (P.b i * θ g)
      rw [read, ← P.hit, ← map_mul, ← map_mul]
      exact (e _).symm
    exact LinearMap.congr_fun eq X
  have hit (g : C) : T (θ g) = τ g := by
    apply (Adjoint.pairing_bijective (K := K) (W := V)).injective
    apply Q.b.ext
    intro i
    rw [← Q.hit, Adjoint.pairing_apply, Adjoint.pairing_apply]
    change tr (T (θ g) * τ (Q.a i)) = tr (τ g * τ (Q.a i))
    rw [test, ← map_mul, ← map_mul]
    exact e _
  have cov (g : C) (X : End K V) : T (θ g * X) = τ g * T X := by
    have eq : T.comp (LinearMap.mulLeft K (θ g)) = (LinearMap.mulLeft K (τ g)).comp T := by
      apply P.b.ext
      intro i
      change T (θ g * P.b i) = τ g * T (P.b i)
      rw [read, ← P.hit, ← map_mul, hit, map_mul]
    exact LinearMap.congr_fun eq X
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  obtain ⟨f, fx⟩ := dual_vector (K := K) x hx
  have nz : T (f.smulRight x) ≠ 0 := by
    intro z
    have t := test (f.smulRight x) 1
    rw [z, zero_mul, map_zero, map_one, mul_one] at t
    unfold tr at t
    rw [LinearMap.trace_smulRight, fx] at t
    exact zero_ne_one t
  obtain ⟨y, hy⟩ : ∃ y, T (f.smulRight x) y ≠ 0 :=
    not_forall.mp (fun h => nz (LinearMap.ext h))
  let U : V →ₗ[K] V :=
    { toFun := fun v => T (f.smulRight v) y
      map_add' := by
        intro v w
        rw [show f.smulRight (v+w) = f.smulRight v + f.smulRight w by
          ext z
          simp [smul_add], map_add, LinearMap.add_apply]
      map_smul' := by
        intro c v
        rw [show f.smulRight (c • v) = c • f.smulRight v by
          ext z
          exact smul_comm (f z) c v, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hu (g : C) (v : V) : U (θ g v) = τ g (U v) := by
    change T (f.smulRight (θ g v)) y = τ g (T (f.smulRight v) y)
    have t : f.smulRight (θ g v) = θ g * f.smulRight v := by
      ext z
      simp only [LinearMap.smulRight_apply, End.mul_apply, map_smul]
    rw [t, cov, End.mul_apply]
  have ne : U ≠ 0 := fun h => hy (LinearMap.congr_fun h x)
  exact ⟨LinearEquiv.ofBijective U (equivariant_bijective a b U ne hu), hu⟩

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
