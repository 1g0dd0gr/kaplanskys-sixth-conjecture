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

public import LeanK6.Rigidity.PeriodMaps.Boundary
public import LeanK6.Rigidity.PeriodMaps.Units

@[expose] public section

/-!
# From boundary tests to arithmetic rigidity (§§4.5–4.6)

The argument uses the geometric hypotheses on the orbifolds and the integrality
criterion for their local systems.
-/
noncomputable section
namespace LeanK6.PeriodMaps
open Period

variable {K G D E : Type*} [Field K] [Group G]
  [AddCommGroup D] [Module K D] [AddCommGroup E] [Module K E]

/-- Vanishing of the first cohomology of a prescribed representation,
expressed in terms of its crossed homomorphisms. -/
def Rigid (ρ : G →* Module.End K E) : Prop :=
  ∀ p : Period K G E, p.T = ρ → p.Principal

/-- Ordered boundary data for one class, including a surjective
identification at the root. The four-point tests are only needed at
vertices of arity four. -/
structure Tests (p : Period K G E) where
  H : Subgroup G
  index : Finite (G ⧸ H)
  I : Type
  J : I → Type
  [groups : ∀ i, Group (J i)]
  t : Tree J K E
  three : ∀ i, t.arity i = 3 → Finite (J i)
  four : ∀ i, t.arity i = 4 → (t.period i).Principal
  root : I
  f : J root →* H
  onto : Function.Surjective f
  identify : (p.pull H.subtype).pull f = t.period root

attribute [instance] Tests.groups

/-- Induction on the arity uses geometric restriction and the four-point
hypotheses for each input period. -/
theorem rigid_of_tests [CharZero K] (ρ : G →* Module.End K E)
    (tests : ∀ p : Period K G E, p.T = ρ → Nonempty (Tests p)) : Rigid ρ := by
  intro p hρ
  obtain ⟨a⟩ := tests p hρ
  letI := a.index
  apply p.finite_index a.H
  apply principal_of_surjective _ a.f a.onto
  rw [a.identify]
  exact boundary a.t a.three a.four a.root

/-- A split inclusion of coefficient systems. In the application the smaller system is
End₀ of one irreducible constituent. -/
structure Summand (τ : G →* Module.End K D) (ρ : G →* Module.End K E) where
  i : D →ₗ[K] E
  π : E →ₗ[K] D
  retract : ∀ z, π (i z) = z
  incl : ∀ g z, i (τ g z) = ρ g (i z)
  proj : ∀ g z, π (ρ g z) = τ g (π z)

/-- Ramification degrees may vary from one peripheral loop to another. -/
def LocalZero (p : Period K G D) (s : Set G) : Prop :=
  ∀ t ∈ s, ∃ l : ℕ, l ≠ 0 ∧ ∃ v, p.b (t ^ l) = p.T (t ^ l) v - v

/-- The cocycle calculation gives vanishing in the summand from the peripheral
restrictions. -/
theorem principal_of_local [CharZero K] (s : Set G) (r : ℕ)
    (N : Subgroup G) [N.Normal]
    (rels : N ≤ Subgroup.normalClosure ((fun t => t ^ r) '' s))
    (ord : ∀ t ∈ s, t ^ r ∈ N)
    (ρ : (G ⧸ N) →* Module.End K E) (rigid : Rigid ρ)
    (p : Period K G D) (inc : Summand p.T (ρ.comp (QuotientGroup.mk' N)))
    (localZero : LocalZero p s) : p.Principal := by
  let σ := ρ.comp (QuotientGroup.mk' N)
  let q : Period K G E := {
    T := σ
    b := inc.i ∘ p.b
    cross := by
      intro g h
      simp only [Function.comp_apply, p.cross, map_add, inc.incl, σ] }
  have hn : N ≤ q.kernel := by
    apply rels.trans
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨t,ht,rfl⟩
    have triv : q.T (t ^ r) = 1 := by
      change ρ (↑(t ^ r) : G ⧸ N) = 1
      rw [(QuotientGroup.eq_one_iff _).mpr (ord t ht), map_one]
    obtain ⟨l,hl,v,hv⟩ := localZero t ht
    refine (q.mem_kernel _).mpr ⟨triv, q.ramified_twist t r l hl triv ⟨inc.i v,?_⟩⟩
    change inc.i (p.b _) = σ _ (inc.i v) - inc.i v
    rw [hv, map_sub, inc.incl]
  have hq : q.Principal := by
    apply q.principal_of_quotient N hn
    intro a ha
    apply rigid a
    apply MonoidHom.ext
    intro x
    obtain ⟨g,rfl⟩ := (show Function.Surjective (QuotientGroup.mk : G → G ⧸ N)
      from QuotientGroup.mk_surjective) x
    rw [ha]
    rfl
  obtain ⟨z,hz⟩ := hq
  refine ⟨inc.π z, ?_⟩
  intro g
  have h : inc.i (p.b g) = z - σ g z := hz g
  have hh := congrArg inc.π h
  simpa only [map_sub, inc.retract, σ, inc.proj] using hh

/-- The Leray comparison needs to detect zero and supply one class
representative satisfying peripheral vanishing. There need not be a
preferred *linear* section of the quotient from cocycles to classes. -/
structure Comparison (X : Type*) [Zero X] (τ : G →* Module.End K D)
    (s : Set G) where
  rep : X → Period K G D
  action : ∀ x, (rep x).T = τ
  localZero : ∀ x, LocalZero (rep x) s
  detect : ∀ x, (rep x).Principal → x = 0

theorem comparison_vanishes [CharZero K] (s : Set G) (r : ℕ)
    (N : Subgroup G) [N.Normal]
    (rels : N ≤ Subgroup.normalClosure ((fun t => t ^ r) '' s))
    (ord : ∀ t ∈ s, t ^ r ∈ N)
    (ρ : (G ⧸ N) →* Module.End K E) (rigid : Rigid ρ)
    (τ : G →* Module.End K D)
    (inc : Summand τ (ρ.comp (QuotientGroup.mk' N)))
    {X : Type*} [Zero X] (c : Comparison X τ s) : Subsingleton X := by
  have zero (x : X) : x = 0 := by
    apply c.detect
    apply principal_of_local s r N rels ord ρ rigid (c.rep x) _ (c.localZero x)
    rw [c.action]
    exact inc
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

/-- The arithmetic conclusion needed on a single constituent. -/
def StableLattice (U : Module.End K D) : Prop :=
  ∃ S : Submodule ℤ D, S.FG ∧ Submodule.span K (S : Set D) = ⊤ ∧ Set.BijOn U S S

variable {n I : Type*} [Fintype n] [DecidableEq n]

/-- If the auxiliary-disk projections of the constituents span the original block, a
nonzero left eigenfunctional survives on at least one constituent. Each constituent
may use its own number field and lattice. -/
theorem unit_of_constituents (A : Matrix n n K)
    (W : I → Type*) [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (U : ∀ i, Module.End K (W i)) (lattice : ∀ i, StableLattice (U i))
    (a : ∀ i, W i →ₗ[K] (n → K)) (span : (⨆ i, LinearMap.range (a i)) = ⊤)
    (commute : ∀ i v, a i (U i v) = A.mulVec (a i v)) (y : K) (hy : A.charpoly.IsRoot y) :
    y ≠ 0 ∧ IsIntegral ℤ y ∧ IsIntegral ℤ y⁻¹ := by
  obtain ⟨f,hf,h⟩ := left_eigenfunctional A hy
  obtain ⟨i,hi⟩ : ∃ i, f.comp (a i) ≠ 0 := by
    by_contra! hall
    apply hf
    rw [← LinearMap.ker_eq_top, eq_top_iff, ← span]
    apply iSup_le
    intro i v hv
    obtain ⟨z,rfl⟩ := LinearMap.mem_range.mp hv
    exact LinearMap.mem_ker.mpr (LinearMap.congr_fun (hall i) z)
  obtain ⟨S,fg,sp,bij⟩ := lattice i
  apply unit_of_stable_lattice S fg sp (U i) bij _ hi y
  intro x
  rw [LinearMap.comp_apply, commute, h, LinearMap.comp_apply]

/-- §4.6 under the ordered tests, the injective comparison with local
conditions, and the integrality criterion for vanishing intersection H¹.
The representation splitting and padding maps specify the passage
between blocks. -/
theorem units_of_rigidity [CharZero K] (s : Set G) (r : ℕ)
    (N : Subgroup G) [N.Normal]
    (rels : N ≤ Subgroup.normalClosure ((fun t => t ^ r) '' s))
    (ord : ∀ t ∈ s, t ^ r ∈ N)
    (ρ : (G ⧸ N) →* Module.End K E)
    (rigid : Rigid ρ)
    (D : I → Type*) [∀ i, AddCommGroup (D i)] [∀ i, Module K (D i)]
    (τ : ∀ i, G →* Module.End K (D i))
    (inc : ∀ i, Summand (τ i) (ρ.comp (QuotientGroup.mk' N)))
    (X : I → Type*) [∀ i, Zero (X i)] (c : ∀ i, Comparison (X i) (τ i) s)
    (A : Matrix n n K)
    (W : I → Type*) [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (U : ∀ i, Module.End K (W i))
    (arithmetic : ∀ i, Subsingleton (X i) → StableLattice (U i))
    (a : ∀ i, W i →ₗ[K] (n → K)) (span : (⨆ i, LinearMap.range (a i)) = ⊤)
    (commute : ∀ i v, a i (U i v) = A.mulVec (a i v)) (y : K) (hy : A.charpoly.IsRoot y) :
    y ≠ 0 ∧ IsIntegral ℤ y ∧ IsIntegral ℤ y⁻¹ := by
  refine unit_of_constituents A W U (fun i => arithmetic i ?_) a span commute y hy
  exact comparison_vanishes s r N rels ord ρ rigid (τ i) (inc i) (c i)

/-- Rigidity from the ordered boundary tests. -/
theorem units_of_tests [CharZero K] (s : Set G) (r : ℕ)
    (N : Subgroup G) [N.Normal]
    (rels : N ≤ Subgroup.normalClosure ((fun t => t ^ r) '' s))
    (ord : ∀ t ∈ s, t ^ r ∈ N)
    (ρ : (G ⧸ N) →* Module.End K E)
    (tests : ∀ p : Period K (G ⧸ N) E, p.T = ρ → Nonempty (Tests p))
    (D : I → Type*) [∀ i, AddCommGroup (D i)] [∀ i, Module K (D i)]
    (τ : ∀ i, G →* Module.End K (D i))
    (inc : ∀ i, Summand (τ i) (ρ.comp (QuotientGroup.mk' N)))
    (X : I → Type*) [∀ i, Zero (X i)] (c : ∀ i, Comparison (X i) (τ i) s)
    (A : Matrix n n K)
    (W : I → Type*) [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (U : ∀ i, Module.End K (W i))
    (arithmetic : ∀ i, Subsingleton (X i) → StableLattice (U i))
    (a : ∀ i, W i →ₗ[K] (n → K)) (span : (⨆ i, LinearMap.range (a i)) = ⊤)
    (commute : ∀ i v, a i (U i v) = A.mulVec (a i v)) (y : K) (hy : A.charpoly.IsRoot y) :
    y ≠ 0 ∧ IsIntegral ℤ y ∧ IsIntegral ℤ y⁻¹ := by
  exact units_of_rigidity s r N rels ord ρ (rigid_of_tests ρ tests)
    D τ inc X c A W U arithmetic a span commute y hy

end LeanK6.PeriodMaps
