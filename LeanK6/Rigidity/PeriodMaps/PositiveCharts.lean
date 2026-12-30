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

public import LeanK6.ColoredSpheres.RelativeHomology.Retain
public import LeanK6.ColoredSpheres.RelativeHomology.Spin
public import LeanK6.Rigidity.PeriodMaps.ConstantLabel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Extend the descended positive-degree interval to all tensors by
zero on empty slots and by Haar projection off the invariant subspace.
For four unit labels we use the degree-one calculation on the framed
four-point group. -/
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
variable {Ω : Type*}
  (D : Form I (Payload k B 3 →ₗ[k] k) Ω) (S : Set B)
  (hp : ∀ a ∈ S, f a = a) (hmul : ∀ a ∈ S, ∀ b ∈ S, a*b ∈ S)
variable (T : LeanK6.ColoredSpheres.Braid.Crossing k J)

structure PositiveCharts : Prop where
  rotate : ∀ x, x ∈ invSpace (tensorAct τ 3) → F₄ x = x →
    Form.Compare D D (probe x) (probe (spin τ T 2 x)) standard standard.symm
  constantLabel : ∀ e a b c : B, e ∈ invSpace τ → a ∈ invSpace τ →
    b ∈ invSpace τ → c ∈ invSpace τ → f e = e → f a = a → f b = b → f c = c →
    Form.ZeroAlong D (probe (word4 (k:=k) e a b c)) standard
  chamber : ∀ e a b c d : B, e ∈ S → a ∈ S → b ∈ S → c ∈ S → d ∈ S →
    Sides D (P₅ (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d)))))

variable [FiniteDimensional k J] [CharZero k]
  (hs : Function.Involutive (antipode k (A:=J))) (hm : MultActionCompat τ)
  (ht : τ T.curl = 1)

include hf hi hu hp hmul hs hm ht in
theorem PositiveCharts.extend (full : Submodule.span k (insert (1:B) S) = ⊤)
    (h : PositiveCharts τ μ f D S T) :
    Germs τ (project D N₄) μ S where
  full := full
  reduced x := project_equal D N₄ (normalize4_haar τ μ f hf x)
  units e a b c he := project_kill D N₄ (normalize4_unit τ μ f hu e a b c he)
  reversal := by
    intro x _
    apply project_symm
    obtain ⟨hx,hf'⟩ := normalize4_mem τ μ f hf hi x
    have eq := h.rotate _ hx hf'
    rw [spin_fixed τ T hs ht _ _ hx] at eq
    rw [normalize4_cyclic τ μ f hs x]
    exact eq
  trivial := by
    intro e a b c he ha hb hc
    apply project_zero
    rw [normalize4_inv τ μ f hf he ha hb hc]
    have ha' := h.constantLabel (f e) (f a) (f b) (f c)
      (invariant_image τ f hf he) (invariant_image τ f hf ha)
      (invariant_image τ f hf hb) (invariant_image τ f hf hc) (hi e) (hi a) (hi b) (hi c)
    exact ha'
  sides e a b c d he ha hb hc hd :=
    normalize4_sides τ μ f hf D S hp hmul hs hm he ha hb hc hd
      (h.chamber e a b c d he ha hb hc hd)

end LeanK6.PeriodMaps.Unpack
