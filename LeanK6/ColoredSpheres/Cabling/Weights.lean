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

public import LeanK6.ColoredSpheres.Cabling.Corners

@[expose] public section

set_option autoImplicit false

/-!
§4.1. Integrating weight forms for representations of the groups of
twisted spheres gives semisimplicity of the blocks.

The construction of the weight forms is in
`LeanK6/Rigidity/SphereActions/Weights.lean`.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Harmonic
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable

/-- The integrals of the weight forms between the points of the universal covers. -/
structure Weights {h : Theory} {r : ℕ} (M : TwistedSpheres h r) where
  E : ∀ {m : ℕ} (_ : 2 ≤ m) {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
    (Twisted m r →* Module.End ℂ V) → M.X m → M.X m → Module.End ℂ V
  add : ∀ {m : ℕ} (hm : 2 ≤ m) {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Twisted m r →* Module.End ℂ V) (x y z : M.X m), E hm ρ x y+E hm ρ y z = E hm ρ x z
  act : ∀ {m : ℕ} (hm : 2 ≤ m) {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Twisted m r →* Module.End ℂ V) (g : Twisted m r) (x y : M.X m),
      E hm ρ (g • x) (g • y) = ρ g*E hm ρ x y*ρ g⁻¹
  /-- The integrals are compatible with maps of representations. -/
  natural : ∀ {m : ℕ} (hm : 2 ≤ m) {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : Twisted m r →* Module.End ℂ V)
    (σ : Twisted m r →* Module.End ℂ W) (T : V →ₗ[ℂ] W), (∀ g v, T (ρ g v) = σ g (T v)) →
      ∀ x y v, E hm σ x y (T v) = T (E hm ρ x y v)
  zero : ∀ {m : ℕ} (hm : 2 ≤ m) {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Twisted m r →* Module.End ℂ V), Semisimple ρ → ∀ x y, E hm ρ x y = 0
  /-- For an extension of two semisimple representations the integrals are the differences
  of an equivariant function. -/
  two : ∀ {m : ℕ} (hm : 2 ≤ m) {V V₁ V₂ : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [FiniteDimensional ℂ V₂] (ρ₁ : Twisted m r →* Module.End ℂ V₁) (ρ : Twisted m r →* Module.End ℂ V)
    (ρ₂ : Twisted m r →* Module.End ℂ V₂) (i : V₁ →ₗ[ℂ] V) (q : V →ₗ[ℂ] V₂), Function.Injective i →
      Function.Surjective q → (∀ v, q v = 0 ↔ ∃ u, i u = v) → (∀ g u, i (ρ₁ g u) = ρ g (i u)) →
        (∀ g v, q (ρ g v) = ρ₂ g (q v)) → Semisimple ρ₁ → Semisimple ρ₂ →
          ∃ P : M.X m → Module.End ℂ V, (∀ g x, P (g • x) = ρ g*P x*ρ g⁻¹) ∧ (∀ x u, P x (i u) = 0) ∧
            (∀ x v, q (P x v) = q v) ∧ ∀ x y, P y-P x = -E hm ρ x y
  /-- The integrals are compatible with algebraic maps. -/
  pull : ∀ {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (f : Cover.Map (M.cover m) (M.cover n)),
    h.Alg (M.str m hm) (M.str n hn) f → ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
      [FiniteDimensional ℂ V] (ρ : Twisted n r →* Module.End ℂ V) (x y : M.X m),
        E hm (ρ.comp f.hom) x y = E hn ρ (f.map x) (f.map y)

namespace Weights
variable {h : Theory} {r : ℕ} {M : TwistedSpheres h r} (W : Weights M)
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem self {m : ℕ} (hm : 2 ≤ m) (ρ : Twisted m r →* Module.End ℂ V) (x : M.X m) :
    W.E hm ρ x x = 0 := by
  have := W.add hm ρ x x x
  exact left_eq_add.mp this.symm

theorem symm {m : ℕ} (hm : 2 ≤ m) (ρ : Twisted m r →* Module.End ℂ V) (x y : M.X m) :
    W.E hm ρ y x = -W.E hm ρ x y :=
  eq_neg_of_add_eq_zero_left ((W.add hm ρ y x y).trans (W.self hm ρ y))

/-- The integrals along the clutchings with a fixed small sphere. -/
theorem glue_left {t s n a : ℕ} (e : t+s = n+1) (ha : a < t) (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)
    (ρ : Twisted n r →* Module.End ℂ V) (x x' : M.X t) (y : M.X s) :
    W.E ht (ρ.comp (outerHom r e ha (by omega))) x x' = W.E hn ρ (M.glue e ha x y) (M.glue e ha x' y) := by
  have alg := h.comp (h.alg_left (M.str t ht) (M.str s hs) y) (M.glue_alg e ha ht hs hn)
  have p := W.pull ht hn _ alg ρ x x'
  rw [← clutch_inl e ha (by omega)]
  exact p

/-- The integrals along the clutchings with a fixed large sphere. -/
theorem glue_right {t s n a : ℕ} (e : t+s = n+1) (ha : a < t) (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)
    (ρ : Twisted n r →* Module.End ℂ V) (x : M.X t) (y y' : M.X s) :
    W.E hs (ρ.comp (innerHom r e ha)) y y' = W.E hn ρ (M.glue e ha x y) (M.glue e ha x y') := by
  have alg := h.comp (h.alg_right (M.str t ht) (M.str s hs) x) (M.glue_alg e ha ht hs hn)
  have p := W.pull hs hn _ alg ρ y y'
  rw [← clutch_inr e ha (by omega)]
  exact p

/-- The integrals after the rotation of the marks of the four-pointed sphere. -/
theorem turn [NeZero r] (K : RealChambers M) (ρ : Twisted 3 r →* Module.End ℂ V) (x y : M.X 3) :
    W.E (by omega) (ρ.comp (turnFour r)) x y = W.E (by omega) ρ (K.rot x) (K.rot y) :=
  W.pull _ _ _ K.rot_alg ρ x y
end Weights
end LeanK6.PeriodMaps.Harmonic
end
