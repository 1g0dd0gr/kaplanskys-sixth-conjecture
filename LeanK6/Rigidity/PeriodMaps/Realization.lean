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

public import LeanK6.Rigidity.PeriodMaps.ChainComparison
public import LeanK6.Rigidity.PeriodMaps.DiskDescent
public import LeanK6.Rigidity.PeriodMaps.Rigidity

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 4800
set_option maxHeartbeats 650000

/-!
# From Hochschild comparison to the boundary restriction (§§3.4, 4.5)

Hochschild comparison gives a uniform degree cutoff. A class in high
degree is equipped with a tree of restrictions, a period functional,
corner identifications, and four-point specializations. These data give
four-point vanishing, the Hochschild cocycle identity, and an invariant
cobounding functional.
-/
noncomputable section
namespace LeanK6.PeriodMaps

open LinearMap Period

variable {K A B C D E G : Type*} [Field K] [Group G]
  [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
  [AddCommGroup D] [Module K D] [AddCommGroup E] [Module K E]

/-- One chamber calculation for the whole ordered system. The five
corner values are supplied before the Hochschild identity is used.
The subspace U has all four labels trivial, whereas R₃ only requires
three invariant slots. -/
structure Chamber (b₃ : C →ₗ[K] B) (b₄ : D →ₗ[K] C) (R₃ : Submodule K C) where
  ξ : Module.Dual K C
  H₂ : Module.End K B
  H₃ : Module.End K C
  proj : H₂.comp H₂ = H₂
  inv : ξ.comp H₃ = ξ
  compat : H₂.comp b₃ = b₃.comp H₃
  U : Submodule K C
  haar : ∀ x ∈ R₃, H₃ x ∈ U
  trivial : U ≤ ker ξ
  Z : Type
  R : Type
  [mul : Monoid R]
  v : Z → D
  gen : Submodule.span K (Set.range v) = ⊤
  slots : Z → R × R × R × R × R
  f : R → R → R → R → K
  evaluate : ∀ z, let (e,a,b,c,d) := slots z; ξ (b₄ (v z)) = hhValue f e a b c d
  norm : ∀ a b c, f 1 a b c = 0 ∧ f a 1 b c = 0 ∧ f a b 1 c = 0 ∧ f a b c 1 = 0
  reverse : ∀ a b c d, ∃ x y, f a b c d = y - x ∧ f d a b c = x - y
  corner : ∀ z, let (e,a,b,c,d) := slots z
    (e = 1 ∨ a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1) ∨
    ∃ x y z t u : K, f (e*a) b c d = t - z ∧ f e (a*b) c d = u - x ∧
      f e a (b*c) d = z - y ∧ f e a b (c*d) = t - u ∧ f (d*e) a b c = y - x

attribute [instance] Chamber.mul

variable {b₃ : C →ₗ[K] B} {b₄ : D →ₗ[K] C} {R₃ : Submodule K C}

/-- Haar projection replaces the fourth, possibly non-invariant entry. -/
theorem Chamber.on_invariants (ch : Chamber b₃ b₄ R₃) : R₃ ≤ ker ch.ξ := by
  intro x hx
  have h : ch.ξ (ch.H₃ x) = ch.ξ x := LinearMap.congr_fun ch.inv x
  exact mem_ker.mpr (h.symm.trans (mem_ker.mp (ch.trivial (ch.haar x hx))))

theorem Chamber.closed (ch : Chamber b₃ b₄ R₃) : range b₄ ≤ ker ch.ξ := by
  refine boundary_zero ch.v ch.gen ch.slots b₄ ch.ξ ch.f ch.evaluate ch.norm ?_ ch.corner
  intro a b c d
  obtain ⟨x,y,h,k⟩ := ch.reverse a b c d
  rw [h,k,cyclic_difference]

/-- On a four-valent slice, the quotient period has coefficients in
the dual of a disk block A. Its image may differ by a change of origin
from the period under study. -/
structure Slice (ch : Chamber b₃ b₄ R₃) (q : Period K G E) where
  A : Type
  [add : AddCommGroup A]
  [mod : Module K A]
  p : Period K G (Module.Dual K A)
  g₀ : G
  g₁ : G
  rot : Set G
  gen : Subgroup.closure (insert g₀ (insert g₁ rot)) = ⊤
  mark : ∀ g ∈ rot, ∀ z, p.act g z = z
  i : A →ₗ[K] C
  ea : A →ₗ[K] B
  bc : A →ₗ[K] B
  ab : A →ₗ[K] B
  ce : A →ₗ[K] B
  faces : b₃.comp i = (ea + bc) - (ab + ce)
  b₀ : p.b g₀ = 0
  b₁ : p.b g₁ = ch.ξ.comp i - p.T g₁ (ch.ξ.comp i)
  inertia₀ : ∀ φ : Module.Dual K B, φ.comp ch.H₂ = φ →
    p.T g₀ (φ.comp ab) = φ.comp ab ∧ p.T g₀ (φ.comp ce) = φ.comp ce
  inertia₁ : ∀ φ : Module.Dual K B, φ.comp ch.H₂ = φ →
    p.T g₁ (φ.comp ea) = φ.comp ea ∧ p.T g₁ (φ.comp bc) = φ.comp bc
  j : Module.Dual K A →ₗ[K] E
  offset : E
  transport : ∀ g x, j (p.T g x) = q.T g (j x)
  class_eq : ∀ g, q.b g = j (p.b g) + (offset - q.T g offset)

attribute [instance] Slice.add Slice.mod

theorem Slice.principal {ch : Chamber b₃ b₄ R₃} {q : Period K G E}
    (sl : Slice ch q) (hh : ker b₃ ≤ R₃ ⊔ range b₄) : q.Principal := by
  obtain ⟨z,hz⟩ := four_point_principal sl.p sl.g₀ sl.g₁ sl.rot sl.gen sl.mark
    b₃ b₄ R₃ ch.ξ hh ch.on_invariants ch.closed ch.H₂ ch.H₃ ch.proj ch.inv ch.compat
    sl.i sl.ea sl.bc sl.ab sl.ce sl.faces sl.b₀ sl.b₁ sl.inertia₀ sl.inertia₁
  refine ⟨sl.j z + sl.offset, ?_⟩
  intro g
  rw [sl.class_eq, hz, map_sub, sl.transport, map_add]
  abel

/-- Realization of the ordered restriction by the chamber and boundary tree. All
four-valent vertices use one homogeneous complex. -/
structure Realization (p : Period K G E) (b₃ : C →ₗ[K] B)
    (b₄ : D →ₗ[K] C) (R₃ : Submodule K C) where
  H : Subgroup G
  index : Finite (G ⧸ H)
  I : Type
  J : I → Type
  [groups : ∀ i, Group (J i)]
  t : Tree J K E
  three : ∀ i, t.arity i = 3 → Finite (J i)
  ch : Chamber b₃ b₄ R₃
  four : ∀ i, t.arity i = 4 → Slice ch (t.period i)
  root : I
  f : J root →* H
  onto : Function.Surjective f
  identify : (p.pull H.subtype).pull f = t.period root

attribute [instance] Realization.groups

def Realization.tests {p : Period K G E} (a : Realization p b₃ b₄ R₃)
    (hh : ker b₃ ≤ R₃ ⊔ range b₄) : Tests p where
  H := a.H
  index := a.index
  I := a.I
  J := a.J
  t := a.t
  three := a.three
  four i h := (a.four i h).principal hh
  root := a.root
  f := a.f
  onto := a.onto
  identify := a.identify

open LeanK6.ColoredSpheres

/-- From the localized surjectivity and homogeneous comparison of
§3.4 to the rigidity assertion of §4.5, under the geometric realization
hypothesis. This cutoff is independent of the representative or the
particular restrictions, and no group is needed at small degrees. -/
theorem high_rigidity [CharZero K]
    {R M N I ι γ : Type*} [CommRing R] [Algebra K R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module K N] [IsScalarTower K R N] [Fintype ι] [Finite γ] [Finite I]
    (a : Ideal R) (f : M →ₗ[R] N)
    (data : Homogeneous (N := N) K I ι γ a) (hf : SurjAway a f)
    {C₂ C₃ C₄ : (I → ℕ) → Type*}
    [∀ α, AddCommGroup (C₂ α)] [∀ α, AddCommGroup (C₃ α)] [∀ α, AddCommGroup (C₄ α)]
    [∀ α, Module K (C₂ α)] [∀ α, Module K (C₃ α)] [∀ α, Module K (C₄ α)]
    (d₃ : ∀ α, C₃ α →ₗ[K] C₂ α) (d₄ : ∀ α, C₄ α →ₗ[K] C₃ α)
    (r₃ : ∀ α, Submodule K (C₃ α))
    (cmp : ∀ α, ChainComparison f (data.proj α) (d₃ α) (d₄ α) (r₃ α)) :
    ∃ c : ℕ, ∀ α : I → ℕ, (∀ i, c ≤ α i) →
      ∀ (Γ V : Type) [Group Γ] [AddCommGroup V] [Module K V] (ρ : Γ →* Module.End K V),
      (∀ p : Period K Γ V, p.T = ρ → Nonempty (Realization p (d₃ α) (d₄ α) (r₃ α))) →
        Rigid ρ := by
  obtain ⟨c,h⟩ := highChains a f data hf d₃ d₄ r₃ cmp
  refine ⟨c, ?_⟩
  intro α hα Γ V _ _ _ ρ model
  apply rigid_of_tests
  intro p hp
  obtain ⟨m⟩ := model p hp
  exact ⟨m.tests (h α hα)⟩

end LeanK6.PeriodMaps

