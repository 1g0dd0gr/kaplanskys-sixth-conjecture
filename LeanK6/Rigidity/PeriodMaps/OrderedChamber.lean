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

public import LeanK6.Rigidity.PeriodMaps.BoundaryForms
public import LeanK6.Rigidity.PeriodMaps.Realization

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

/-! §§4.3–4.5. A single chamber functional supplies the four-valent
conclusions for every ordered specialization of one period. -/
noncomputable section
namespace LeanK6.PeriodMaps.Canonical
open LinearMap

variable {k B C D E G : Type*} [Field k] [Group G]
  [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
  [AddCommGroup D] [Module k D] [AddCommGroup E] [Module k E]

/-- The root is the ordered subgroup and all the boundary groups are
specified together with the harmonic pullback data. -/
structure OrderedChamber (r n : ℕ) (S : Subgroup G) (u : Period k G E)
    (b₃ : C →ₗ[k] B) (b₄ : D →ₗ[k] C) (R₃ : Submodule k C) where
  I : Type
  J : I → Type
  [groups : ∀ i, Group (J i)]
  tree : OrderedBoundary J k E r
  ch : Chamber b₃ b₄ R₃
  four : ∀ i, tree.n i = 4 → Slice ch (tree.p i)
  root : I
  arity : tree.n root = n
  ordered : J root ≃* S
  identify : (u.pull S.subtype).pull ordered.toMonoidHom = tree.p root

attribute [instance] OrderedChamber.groups

variable {r n : ℕ} {S : Subgroup G} {u : Period k G E}
  {b₃ : C →ₗ[k] B} {b₄ : D →ₗ[k] C} {R₃ : Submodule k C}

theorem OrderedChamber.principal [CharZero k] [NeZero r] [Finite (G ⧸ S)]
    (x : OrderedChamber r n S u b₃ b₄ R₃) (hh : ker b₃ ≤ R₃ ⊔ range b₄) :
    u.Principal := by
  apply u.finite_index S
  apply Period.principal_of_surjective _ x.ordered.toMonoidHom x.ordered.surjective
  rw [x.identify]
  exact x.tree.principal (fun i h => (x.four i h).principal hh) x.root

end LeanK6.PeriodMaps.Canonical
end
