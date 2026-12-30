/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
/-
Naturality of the localization isomorphism, including the specified morphism
of resolutions. This is the comparison needed before passing to the cokernel.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.TorBase

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 190000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology.Outside
open Module LinearMap TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
universe u v


section Square
variable {R X Y U V : Type*} [CommRing R]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  (S : Submonoid R) (f : X →ₗ[R] Y) (g : U →ₗ[R] V) (i : X →ₗ[R] U) (j : Y →ₗ[R] V)
  [IsLocalizedModule S i] [IsLocalizedModule S j]
  (comm : ∀ x, j (f x) = g (i x))

theorem scalar_frac (p : S) (w : X) :
    (p:R) • LocalizedModule.mk w p = LocalizedModule.mk w (1:S) := by
  rw [LocalizedModule.smul'_mk]
  exact LocalizedModule.mk_cancel p w

include comm in
theorem square_iso (z : LocalizedModule S X) :
    IsLocalizedModule.iso S j (LocalizedModule.map S f z) = g (IsLocalizedModule.iso S i z) := by
  induction z using LocalizedModule.induction_on with
  | h x p =>
    apply IsLocalizedModule.smul_injective j p
    simp only [Submonoid.smul_def,LocalizedModule.map_mk,← map_smul,scalar_frac,
      IsLocalizedModule.iso_mk_one,comm]

include comm in
theorem square_onto (hg : Function.Surjective g) : Function.Surjective (LocalizedModule.map S f) := by
  intro y
  obtain ⟨x,hx⟩ := hg (IsLocalizedModule.iso S j y)
  obtain ⟨z,rfl⟩ := (IsLocalizedModule.iso S i).surjective x
  exact ⟨z,(IsLocalizedModule.iso S j).injective ((square_iso S f g i j comm z).trans hx)⟩
end Square

set_option warn.classDefReducibility false
attribute [local instance low] coeffCommutes tensModule
variable (k : Type u) {R B A : Type v} [Field k] [CommRing R] [Algebra k R]
  [Ring B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
  [Ring A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  (S : Submonoid R) (j : B →ₐ[R] A) [IsLocalizedModule S j.toLinearMap]
local notation "T" => B ⊗[k] Bᵐᵒᵖ
local notation "L" => A ⊗[k] Aᵐᵒᵖ

local notation "φ" => AlgHom.toRingHom (joint k j)
variable {P Q : ℕ → Type v}
  [∀ i, AddCommGroup (P i)] [∀ i, Module (B ⊗[k] Bᵐᵒᵖ) (P i)]
  [∀ i, Module k (P i)] [∀ i, IsScalarTower k (B ⊗[k] Bᵐᵒᵖ) (P i)]
  [∀ i, AddCommGroup (Q i)] [∀ i, Module (A ⊗[k] Aᵐᵒᵖ) (Q i)]
  [∀ i, Module k (Q i)] [∀ i, IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) (Q i)]
  (d : ∀ n, P (n+1) →ₗ[B ⊗[k] Bᵐᵒᵖ] P n)
  (b : ∀ n, Q (n+1) →ₗ[A ⊗[k] Aᵐᵒᵖ] Q n)
  (f : ∀ n, P n →ₛₗ[(joint k j).toRingHom] Q n)
  (comm : ∀ n x, b n (f (n+1) x) = f n (d n x))

variable {P' Q' : ℕ → Type v}
  [∀ i, AddCommGroup (P' i)] [∀ i, Module (B ⊗[k] Bᵐᵒᵖ) (P' i)]
  [∀ i, Module k (P' i)] [∀ i, IsScalarTower k (B ⊗[k] Bᵐᵒᵖ) (P' i)]
  [∀ i, AddCommGroup (Q' i)] [∀ i, Module (A ⊗[k] Aᵐᵒᵖ) (Q' i)]
  [∀ i, Module k (Q' i)] [∀ i, IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) (Q' i)]
  (d' : ∀ n, P' (n+1) →ₗ[B ⊗[k] Bᵐᵒᵖ] P' n)
  (b' : ∀ n, Q' (n+1) →ₗ[A ⊗[k] Aᵐᵒᵖ] Q' n)
  (f' : ∀ n, P' n →ₛₗ[(joint k j).toRingHom] Q' n)
  (comm' : ∀ n x, b' n (f' (n+1) x) = f' n (d' n x))
  (g : ∀ n, P n →ₗ[B ⊗[k] Bᵐᵒᵖ] P' n)
  (c : ∀ n, (d' n).comp (g (n+1)) = (g n).comp (d n))
  (h : ∀ n, Q n →ₗ[A ⊗[k] Aᵐᵒᵖ] Q' n)
  (c' : ∀ n, (b' n).comp (h (n+1)) = (h n).comp (b n))

omit [IsLocalizedModule S j.toLinearMap] in
theorem tor_square (sq : ∀ n x, f' n (g n x) = h n (f n x)) (n : ℕ) (x : homolog k R B d n) :
    torMap k j d' b' f' comm' n (Resolution.onTor d d' g c k R B n x) =
    Resolution.onTor b b' h c' k R A n (torMap k j d b f comm n x) := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    apply congrArg (Submodule.Quotient.mk (p:=bdR k R A b' n))
    apply Subtype.ext
    change induce k j (f' (n+1)) (tens k B (g (n+1)) x.val) =
      tens k A (h (n+1)) (induce k j (f (n+1)) x.val)
    generalize x.val = z
    induction z using pairs_induction k with
    | add x y hx hy => simp only [map_add,hx,hy]
    | pure u z => rw [tens_pair,induce_pair,induce_pair,tens_pair,sq]

end Divisibility.InvariantHomology.Outside
