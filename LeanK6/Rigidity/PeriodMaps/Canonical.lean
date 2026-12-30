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

public import LeanK6.Rigidity.PeriodMaps.Cochain

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

/-! §§4.1 and 4.5. The prism relation and the two families of slices.

The inputs on canonical forms express uniqueness, functoriality for
isomorphisms and pullback to the two algebraic endpoints. The prism
identity is imposed on cocycles, so the identification of the two
cohomology classes is a conclusion. -/
noncomputable section
namespace LeanK6.PeriodMaps.Canonical
open Cochain

variable {k E D A B : Type*} [Field k] [AddCommGroup E] [Module k E]
  [AddCommGroup D] [Module k D] [Group A] [Group B]

section Transport
variable (ρ : A →* Module.End k E) (σ : A →* Module.End k D) (f : E →ₗ[k] D)
  (equiv : ∀ g z, f (ρ g z) = σ g (f z))

def mapZ : Z ρ →ₗ[k] Z σ where
  toFun b := ⟨fun g => f (b.val g), fun g h => by
    change f (b.val (g * h)) = f (b.val g) + σ g (f (b.val h))
    rw [b.property g h, map_add, equiv]⟩
  map_add' u v := Subtype.ext (funext fun g => map_add f (u.val g) (v.val g))
  map_smul' c u := Subtype.ext (funext fun g => map_smul f c (u.val g))

def mapH : H1 ρ →ₗ[k] H1 σ :=
  Submodule.mapQ _ _ (mapZ ρ σ f equiv) (by
    rintro _ ⟨v, rfl⟩
    refine ⟨f v, Subtype.ext (funext fun g => ?_)⟩
    change f v - σ g (f v) = f (v - ρ g v)
    rw [map_sub, equiv])

theorem prism_linear (p : Period k A E) (q : Period k A D)
    (u : E →ₗ[k] D) (eq : ∀ g z, u (p.T g z) = q.T g (u z))
    (t : D) (h : ∀ g, q.b g = u (p.b g) + (t - q.T g t)) :
    mapH p.T q.T u eq (cls p) = cls q := by
  let z₁ : Z p.T := ⟨p.b, p.cross⟩
  let z₂ : Z q.T := ⟨q.b, q.cross⟩
  let z := mapZ p.T q.T u eq z₁
  have rel : z₂ = z + diff q.T t := Subtype.ext (funext h)
  change (Submodule.Quotient.mk z : H1 q.T) = Submodule.Quotient.mk z₂
  have zero : (Submodule.Quotient.mk (diff q.T t) : H1 q.T) = 0 :=
    Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨t, rfl⟩
  rw [rel, Submodule.Quotient.mk_add, zero, add_zero]

theorem prism_class (p : Period k A E) (q : Period k A D)
    (u : E ≃ₗ[k] D) (eq : ∀ g z, u (p.T g z) = q.T g (u z))
    (t : D) (h : ∀ g, q.b g = u (p.b g) + (t - q.T g t)) :
    mapH p.T q.T u.toLinearMap eq (cls p) = cls q :=
  prism_linear p q u.toLinearMap eq t h

/-- The lower-left block of naturality for the direct sum and its
shear gives naturality for an arbitrary coefficient morphism. -/
theorem natural_of_direct_sum {P Q : Type*} [AddCommGroup P] [Module k P]
    [AddCommGroup Q] [Module k Q]
    (α : E →ₗ[k] P) (β : D →ₗ[k] Q) (v : E →ₗ[k] D) (w : P →ₗ[k] Q)
    (shear : ∀ x y, (α x, β (y + v x)) = (α x, β y + w (α x))) (x : E) :
    β (v x) = w (α x) := by
  simpa using congrArg Prod.snd (shear x 0)

end Transport

section Slices
variable {X Y : Type} (TX : X → Type) [∀ x, AddCommGroup (TX x)] [∀ x, Module k (TX x)]

/-- Tangents and fibers use coordinates at each point. The chosen path
to each endpoint need only give the affine prism identity on periods.
The comparison of canonical forms uses the flat isomorphism at each point. -/
structure Family (Y : Type) (q : Period k A E) where
  base : Y
  p : Y → Period k A E
  origin : p base = q
  transport : ∀ y : Y, E ≃ₗ[k] E
  equiv : ∀ y g z, transport y ((p base).T g z) = (p y).T g (transport y z)
  offset : Y → E
  prism : ∀ y g, (p y).b g = transport y ((p base).b g) +
    (offset y - (p y).T g (offset y))
  parallel : Y → X → (E ≃ₗ[k] E)
  form : ∀ y, H1 (p y).T →ₗ[k] (∀ x, TX x →ₗ[k] E)
  natural : ∀ y c x v, form y
    (mapH (p base).T (p y).T (transport y).toLinearMap (equiv y) c) x v =
    parallel y x (form base c x v)

variable {TX} {q : Period k A E} (s : Family TX Y q)

theorem Family.slice (y : Y) (x : X) (v : TX x) :
    s.form y (cls (s.p y)) x v = s.parallel y x (s.form s.base (cls (s.p s.base)) x v) := by
  rw [← prism_class _ _ (s.transport y) (s.equiv y) (s.offset y) (s.prism y)]
  exact s.natural y _ x v

theorem Family.vanish (h : q.Principal) (y : Y) (x : X) (v : TX x) :
    s.form y (cls (s.p y)) x v = 0 := by
  have hz : cls (s.p s.base) = 0 := (class_zero _).mpr (s.origin.symm ▸ h)
  rw [s.slice y x v, hz, map_zero]
  exact map_zero _

end Slices

/-- Pullback to a product of ordered root stacks. Both fixed slices
pass through chosen trivalent base points on the other factor. -/
structure ProductForm (q : Period k (A × B) E) where
  X : Type
  Y : Type
  TX : X → Type
  TY : Y → Type
  [ax : ∀ x, AddCommGroup (TX x)]
  [mx : ∀ x, Module k (TX x)]
  [ay : ∀ y, AddCommGroup (TY y)]
  [my : ∀ y, Module k (TY y)]
  left : Family TX Y (q.pull (MonoidHom.inl A B))
  right : Family TY X (q.pull (MonoidHom.inr A B))
  form : H1 q.T →ₗ[k] (∀ x y, (TX x × TY y) →ₗ[k] E)
  faithful : Function.Injective form
  pull₁ : ∀ x y u, form (cls q) x y (u, 0) = left.form y (cls (left.p y)) x u
  pull₂ : ∀ x y v, form (cls q) x y (0, v) = right.form x (cls (right.p x)) y v

attribute [instance] ProductForm.ax ProductForm.mx ProductForm.ay ProductForm.my

theorem ProductForm.principal {q : Period k (A × B) E} (s : ProductForm q)
    (h₁ : (q.pull (MonoidHom.inl A B)).Principal)
    (h₂ : (q.pull (MonoidHom.inr A B)).Principal) :
    q.Principal := by
  apply (class_zero q).mp
  apply s.faithful
  rw [map_zero]
  funext x y
  apply LinearMap.ext
  rintro ⟨u, v⟩
  change s.form (cls q) x y (u, v) = 0
  rw [show (u, v) = (u, 0) + (0, v) by simp, map_add, s.pull₁, s.pull₂,
    s.left.vanish h₁, s.right.vanish h₂, zero_add]

end LeanK6.PeriodMaps.Canonical
end
