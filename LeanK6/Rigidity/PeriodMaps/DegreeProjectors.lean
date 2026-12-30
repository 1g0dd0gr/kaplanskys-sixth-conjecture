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

public import LeanK6.Rigidity.PeriodMaps.PositiveCharts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! Restricting the primitive data to selected coefficient subspaces
before extending by projection. -/
noncomputable section
open Module TensorProduct LinearMap HopfAlgebra Coalgebra
namespace LeanK6.PeriodMaps.Unpack
open LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 5000
universe u v
variable {k : Type u} {B : Type v} [Field k] [Ring B] [Algebra k B]
open LeanK6.TraceBounds.AntipodeTrace LeanK6.ColoredSpheres Braid.RibbonOperators InvariantIntegral
variable {J : Type*} [Ring J] [HopfAlgebra k J] (τ : J →ₐ[k] Module.End k B)
variable (μ : Integral k J) (f : Module.End k B) (hf : Equivariant τ τ f)
  (hi : ∀ x, f (f x) = f x) (hu : f 1 = 0)
local notation "P₄" => tensorAct τ 3 μ.e
local notation "P₅" => tensorAct τ 4 μ.e
local notation "F₄" => cut4 f
local notation "N₄" => normalize4 τ μ f
open Atlas Pentagon
open scoped unitInterval
variable {Ω : Type*} {X G : Type*} [Group G] [AddCommGroup X] [Module k X]
  (u : Period k G (Dual k X))
  (D : Form I (Payload k B 3 →ₗ[k] k) Ω) (S : Set B)
  (hp : ∀ a ∈ S, f a = a) (hmul : ∀ a ∈ S, ∀ b ∈ S, a*b ∈ S)
variable (r : ℕ) (T : LeanK6.ColoredSpheres.Braid.Crossing k J)
variable (q : Module.End k (Payload k B 3)) (bnd : Module.End k (Payload k B 4))
  (A L : Payload k B 3 → Prop) (V : Payload k B 4 → Prop)

structure Restricted : Prop where
  rotate : ∀ x, A x → Form.Compare D D (probe x) (probe (spin τ T 2 x)) standard standard.symm
  labelled : ∀ x, L x → x ∈ Submodule.span k {z | Canonical.labelGerm D u r z}
  pentagon : ∀ y, V y → Sides D y

structure Projectors : Prop where
  fixed : ∀ x, x ∈ invSpace (tensorAct τ 3) → F₄ x = x →
    A (q x) ∧ q x ∈ invSpace (tensorAct τ 3)
  cyclic : ∀ x, q (peel k B 2 x) = peel k B 2 (q x)
  tok : ∀ e a b c : B, e ∈ invSpace τ → a ∈ invSpace τ →
    b ∈ invSpace τ → c ∈ invSpace τ → f e = e → f a = a → f b = b → f c = c →
    L (q (word4 e a b c))
  five : ∀ e a b c d : B, e ∈ S → a ∈ S → b ∈ S → c ∈ S → d ∈ S →
    V (bnd (P₅ (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d))))))
  edge : ∀ i w, face k B 3 i (bnd w) = q (face k B 3 i w)
  last : ∀ w, lastFace k B 3 (bnd w) = q (lastFace k B 3 w)

theorem Projectors.sides (s : Projectors τ μ f S q bnd A L V)
    (w : Payload k B 4) (h : Sides D (bnd w)) :
    Sides (project D q) w := by
  obtain ⟨H,h₀,h₁,h₂,h₃,h₄⟩ := h
  rw [s.edge] at h₀ h₁ h₂ h₃
  rw [s.last] at h₄
  exact ⟨H,h₀,h₁,h₂,h₃,h₄⟩

variable (hs : Function.Involutive (antipode k (A:=J))) (ht : τ T.curl = 1)
include hs ht in
theorem Projectors.positive [NeZero r] [CharZero k] (s : Projectors τ μ f S q bnd A L V)
    (h : Restricted τ u D r T A L V) :
    PositiveCharts τ μ f (project D q) S T where
  rotate := by
    intro x hx hpos
    obtain ⟨h₁,h₂⟩ := s.fixed x hx hpos
    apply project_symm D q
    rw [spin_fixed τ T hs ht _ _ hx,s.cyclic,← spin_fixed τ T hs ht _ _ h₂]
    exact h.rotate _ h₁
  constantLabel := by
    intro e a b c he ha hb hc he' ha' hb' hc'
    exact project_zero D q (Canonical.label_span_zero D
      (h.labelled _ (s.tok e a b c he ha hb hc he' ha' hb' hc')))
  chamber := by
    intro e a b c d he ha hb hc hd
    exact s.sides _ _ _ _ _ _ _ _ _ _ _ (h.pentagon _ (s.five e a b c d he ha hb hc hd))

end LeanK6.PeriodMaps.Unpack

