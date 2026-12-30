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

public import LeanK6.Rigidity.HarmonicForms.Canonical

@[expose] public section

/-!
# Lemma 4.1

A smooth proper Kähler algebraic stack is recorded by the action of its fundamental
group on its universal cover (`Cover`, `Theory.Str`), and a map by a lift to the
universal covers. A local system is a representation of the fundamental group, in the
parallel trivialization on the universal cover, and a closed one-form is recorded by
its integrals between two points of the universal cover.

The points d, d' of D are given by points of the universal cover. A path γ : d → d' in
the orbifold D, up to homotopy, is the element g of the group of D for which the lift
of γ starting at d ends at g • d'. The automorphisms of an object are among these
paths.

`lemma_4_1` holds for every theory of canonical representatives with the properties
described in §4.1, and `lemma_4_1_kahler` is its case for the theory constructed in
`LeanK6/Rigidity/HarmonicForms/Canonical.lean`.
-/
noncomputable section

set_option autoImplicit false

namespace LeanK6.Statements.Slices
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic Cochain Canonical Elliptic

theorem prism_identity {V : Type*} [AddCommGroup V] {u v p q : V} (e : u + p = q + v) :
    -u - -v = p - q := by
  rw [eq_sub_of_add_eq' e.symm]; abel

variable {A D N : Cover} (f : Cover.Map (A.prod D) N)

/-- The map f_d : a ↦ f(a,d). -/
def slice (d : D.space) : Cover.Map A N := f.comp (A.left D d)

/-- The loop of f along a path of D. -/
def along (g : D.group) : N.group := f.hom (1,g)

/-- The lift of a ↦ f(a,γ) ends at the translate of f_{d'} by `along f g`. -/
theorem slice_end (d' : D.space) (g : D.group) (a : A.space) :
    (slice f (g • d')).map a = along f g • (slice f d').map a := by
  refine Eq.trans ?_ (f.equiv (1,g) (a,d'))
  exact congrArg f.map (Prod.ext (one_smul A.group a).symm rfl)

theorem along_commute (d : D.space) (g : D.group) (a : A.group) :
    (along f g)⁻¹ * (slice f d).hom a = (slice f d).hom a * (along f g)⁻¹ := by
  have h : along f g * (slice f d).hom a = (slice f d).hom a * along f g := by
    refine (f.hom.map_mul (1,g) (a,1)).symm.trans (Eq.trans ?_ (f.hom.map_mul (a,1) (1,g)))
    exact congrArg f.hom (Prod.ext ((one_mul a).trans (mul_one a).symm)
      ((mul_one g).trans (one_mul g).symm))
  rw [inv_mul_eq_iff_eq_mul,← mul_assoc,h,mul_assoc,mul_inv_cancel,mul_one]

variable {E : Type} [AddCommGroup E] [Module ℂ E] (ρ : N.group →* Module.End ℂ E)

/-- The parallel transport P_γ along f(a,γ). -/
def transport (g : D.group) : E ≃ₗ[ℂ] E where
  __ := ρ (along f g)⁻¹
  invFun := ρ (along f g)
  left_inv x := by
    change (ρ (along f g) * ρ (along f g)⁻¹) x = x
    rw [← map_mul,mul_inv_cancel,map_one]; rfl
  right_inv x := by
    change (ρ (along f g)⁻¹ * ρ (along f g)) x = x
    rw [← map_mul,inv_mul_cancel,map_one]; rfl

theorem transport_apply (g : D.group) (x : E) : transport f ρ g x = ρ (along f g)⁻¹ x := rfl

/-- The transport along a composite path is the composite of the transports. -/
theorem transport_comp (g g' : D.group) (x : E) :
    transport f ρ (g*g') x = transport f ρ g' (transport f ρ g x) := by
  have h : along f (g*g') = along f g * along f g' := by
    refine Eq.trans ?_ (f.hom.map_mul (1,g) (1,g'))
    exact congrArg f.hom (Prod.ext (one_mul (1 : A.group)).symm rfl)
  rw [transport_apply,transport_apply,transport_apply,h,mul_inv_rev,map_mul]; rfl

/-- P_γ is a flat isomorphism from f_d^* E to f_{d'}^* E. -/
theorem transport_flat (d d' : D.space) (g : D.group) (a : A.group) (x : E) :
    (transport f ρ g).toLinearMap (ρ.comp (slice f d).hom a x) =
      ρ.comp (slice f d').hom a ((transport f ρ g).toLinearMap x) := by
  change (ρ (along f g)⁻¹ * ρ ((slice f d).hom a)) x = (ρ ((slice f d).hom a) * ρ (along f g)⁻¹) x
  rw [← map_mul,← map_mul,along_commute]

/-- Homotopy invariance with local coefficients: (4.1) holds in cohomology. The difference
of the two cocycles is the coboundary given by the prism operator. -/
theorem slice_class (d d' : D.space) (g : D.group) (c : H1 ρ) :
    mapH (ρ.comp (slice f d).hom) (ρ.comp (slice f d').hom) (transport f ρ g).toLinearMap
      (transport_flat f ρ d d' g) (restrict ρ (slice f d).hom c) =
      restrict ρ (slice f d').hom c := by
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ c
  refine (Submodule.Quotient.eq _).mpr ⟨-b.val (along f g)⁻¹,Subtype.ext (funext fun a => ?_)⟩
  change -b.val (along f g)⁻¹ - ρ ((slice f d).hom a) (-b.val (along f g)⁻¹) =
    ρ (along f g)⁻¹ (b.val ((slice f d).hom a)) - b.val ((slice f d).hom a)
  have e := congrArg b.val (along_commute f d g a)
  rw [b.property,b.property] at e
  rw [map_neg]
  exact prism_identity e

section Main
variable [FiniteDimensional ℂ E] (h : Theory) {sA : h.Str A} {sD : h.Str D} {sN : h.Str N}

/-- The map f_d is algebraic. -/
theorem slice_algebraic (hf : h.Alg (h.prod sA sD) sN f) (d : D.space) :
    h.Alg sA sN (slice f d) := h.comp (h.alg_left sA sD d) hf

set_option backward.isDefEq.respectTransparency false in
theorem lemma_4_1_flat {F : Type} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (s : h.Str A) (ρ : A.group →* Module.End ℂ E) (σ : A.group →* Module.End ℂ F)
    (P : E →ₗ[ℂ] F) (flat : ∀ g z, P (ρ g z) = σ g (P z))
    (ss : Semisimple ρ) (ss' : Semisimple σ) (c : H1 ρ) (c' : H1 σ)
    (homotopy : mapH ρ σ P flat c = c') (x y : A.space) :
    h.form s σ c' x y = P (h.form s ρ c x y) := by
  rw [← homotopy]
  have e := (h.lift_natural s (MonoidHom.id A.group) id y ρ σ ss ss').map P flat c x
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact e

theorem lemma_4_1_on_slices
    (hf : ∀ d, h.Alg sA sN (slice f d)) (hρ : Semisimple ρ) (c : H1 ρ)
    (d d' : D.space) (γ : D.group) (x y : A.space) :
    h.form sN ρ c ((slice f d').map x) ((slice f d').map y) =
      transport f ρ γ (h.form sN ρ c ((slice f d).map x) ((slice f d).map y)) := by
  -- the endpoints are algebraic, so the pullbacks of the local system are semisimple
  have ss := h.semisimple (hf d) ρ hρ
  -- and the pullbacks of the form are the canonical representatives
  rw [← h.pull (hf d) ρ hρ,← h.pull (hf d') ρ hρ]
  -- taking these representatives commutes with P_γ
  exact lemma_4_1_flat h sA _ _ (transport f ρ γ).toLinearMap (transport_flat f ρ d d' γ)
    ss (h.semisimple (hf d') ρ hρ) _ _ (slice_class f ρ d d' γ c) x y

/-- **Lemma 4.1.** Let f : A × D → N be algebraic, E a semisimple local system on N and ω the
canonical harmonic representative of a class c of degree one. For a path γ : d → d' in D,
f_{d'}^* ω = P_γ f_d^* ω. -/
theorem lemma_4_1 (hf : h.Alg (h.prod sA sD) sN f) (hρ : Semisimple ρ) (c : H1 ρ)
    (d d' : D.space) (γ : D.group) (x y : A.space) :
    h.form sN ρ c ((slice f d').map x) ((slice f d').map y) =
      transport f ρ γ (h.form sN ρ c ((slice f d).map x) ((slice f d).map y)) :=
  lemma_4_1_on_slices f ρ h (slice_algebraic f h hf) hρ c d d' γ x y
end Main

/-- **Lemma 4.1** for compact Kähler orbifolds, given by a proper cocompact action of the
fundamental group on the universal cover by holomorphic isometries, and a holomorphic map. -/
theorem lemma_4_1_kahler [FiniteDimensional ℂ E] (sA : Model A) (sD : Model D) (sN : Model N)
    (hf : ClosedHermitianForm.Hol (sA.prod sD).K sN.K f.map) (hρ : Semisimple ρ) (c : H1 ρ)
    (d d' : D.space) (γ : D.group) (x y : A.space) :
    sN.form ρ c ((slice f d').map x) ((slice f d').map y) =
      transport f ρ γ (sN.form ρ c ((slice f d).map x) ((slice f d).map y)) :=
  lemma_4_1 (sA := sA) (sD := sD) (sN := sN) f ρ theory hf hρ c d d' γ x y

end LeanK6.Statements.Slices
