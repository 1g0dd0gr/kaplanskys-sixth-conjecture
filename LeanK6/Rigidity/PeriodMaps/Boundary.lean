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

public import LeanK6.Rigidity.PeriodMaps.Affine
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

/-!
# Boundary restriction and reduction to four-valent slices (§§4.2, 4.5)

For a semisimple representation of a product, an equivariant projection
onto the first factor's invariants gives an algebraic form of the two-slice
argument on crossed homomorphisms. The reduction uses injectivity of
boundary restriction, the gerbe maps and the specified splittings.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Period

variable {K G E A B : Type*} [Field K] [Group G] [AddCommGroup E] [Module K E]
  [Group A] [Group B] (p : Period K G E)

def pull (f : A →* G) : Period K A E where
  T := p.T.comp f
  b := p.b ∘ f
  cross a b := by simp [p.cross]

@[simp] theorem pull_act (f : A →* G) (a : A) (z : E) :
    (p.pull f).act a z = p.act (f a) z := rfl

theorem principal_pull (f : A →* G) (h : p.Principal) : (p.pull f).Principal := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z,fun a => hz (f a)⟩

/-- Pullback along a surjection is injective on H¹ for the pulled-back action. This
applies to a gerbe inducing a surjection on fundamental groups. -/
theorem principal_of_surjective (f : A →* G) (onto : Function.Surjective f)
    (h : (p.pull f).Principal) : p.Principal := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z,?_⟩
  intro g
  obtain ⟨a,rfl⟩ := onto g
  exact hz a

/-- Average the orbit of any point fixed by a finite-index subgroup.
No normality of that subgroup is required. -/
theorem finite_index [CharZero K] (H : Subgroup G) [Finite (G ⧸ H)]
    (h : (p.pull H.subtype).Principal) : p.Principal := by
  classical
  letI := Fintype.ofFinite (G ⧸ H)
  obtain ⟨x,hx⟩ := (p.pull H.subtype).principal_iff.mp h
  have hfix (g : G) (hg : g ∈ H) : p.act g x = x := hx ⟨g,hg⟩
  choose rep hrep using (show Function.Surjective (QuotientGroup.mk : G → G ⧸ H)
    from QuotientGroup.mk_surjective)
  let v : G ⧸ H → E := fun i => p.act (rep i) x
  have repr (g : G) : v ↑g = p.act g x := by
    let a := rep (g : G ⧸ H)
    have ha : g⁻¹ * a ∈ H := QuotientGroup.eq.mp (hrep (g : G ⧸ H)).symm
    have hv := p.act_mul g (g⁻¹ * a) x
    rw [mul_inv_cancel_left, hfix _ ha] at hv
    exact hv
  have perm (g : G) (i : G ⧸ H) : p.act g (v i) = v (g • i) := by
    induction i using QuotientGroup.induction_on with
    | _ a =>
      change p.act g (v ↑a) = v ↑(g*a)
      rw [repr, repr, p.act_mul]
  let m : K := Fintype.card (G ⧸ H)
  have hm : m ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply p.principal_iff.mpr
  refine ⟨m⁻¹ • ∑ i, v i, ?_⟩
  intro g
  have heq : ∑ i, p.act g (v i) = ∑ i, v i := by
    simp only [perm]
    exact Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm (G ⧸ H)) v
  simp only [act, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ← map_sum, ← Nat.cast_smul_eq_nsmul K] at heq
  change p.T g (∑ i, v i) + m • p.b g = ∑ i, v i at heq
  have he := congrArg (fun w => m⁻¹ • w) heq
  simp only [smul_add, inv_smul_smul₀ hm] at he
  rw [act, map_smul]
  exact he

theorem finite_group [CharZero K] [Finite G] : p.Principal := by
  letI : Finite (G ⧸ (⊥ : Subgroup G)) := Finite.of_surjective
    (QuotientGroup.mk : G → G ⧸ (⊥ : Subgroup G)) QuotientGroup.mk_surjective
  apply p.finite_index ⊥
  refine ⟨0,?_⟩
  rintro ⟨g,hg⟩
  rw [Subgroup.mem_bot] at hg
  subst g
  change p.b 1 = 0 - p.T 1 0
  simp

theorem act_add (g : G) (x y : E) :
    p.act g (x+y) = p.act g x + p.T g y := by
  simp only [act, map_add]
  abel

/-- A commuting projection onto the invariants for the first slice.
The full system may have nontrivial monodromy in either direction. -/
structure SplitInvariants (q : Period K (A × B) E) where
  π : Module.End K E
  fixed : ∀ a z, q.T (a,1) (π z) = π z
  retract : ∀ z, (∀ a, q.T (a,1) z = z) → π z = z
  commute : ∀ b z, π (q.T (1,b) z) = q.T (1,b) (π z)

/-- Semisimplicity in the invariant-complement formulation. -/
def SplitAction : Prop :=
  ∀ W : Submodule K E, (∀ g x, x ∈ W → p.T g x ∈ W) →
    ∃ U : Submodule K E, IsCompl W U ∧ ∀ g x, x ∈ U → p.T g x ∈ U

/-- Semisimplicity on the second slice gives a projection onto the invariants of the first
slice, since these invariants form a stable subspace. -/
theorem split_invariants (q : Period K (A × B) E)
    (semi : (q.pull (MonoidHom.inr A B)).SplitAction) :
    Nonempty (SplitInvariants q) := by
  let W : Submodule K E := {
    carrier := {x | ∀ a, q.T (a,1) x = x}
    add_mem' := by
      intro x y hx hy a
      rw [map_add,hx a,hy a]
    zero_mem' := by intro a; rw [map_zero]
    smul_mem' := by intro c x hx a; rw [map_smul,hx a] }
  have stable (b : B) (x : E) (hx : x ∈ W) : q.T (1,b) x ∈ W := by
    intro a
    rw [← mul_apply_eq_comp, ← map_mul,
      show ((a,1) : A × B) * (1,b) = (1,b) * (a,1) by simp,
      map_mul, mul_apply_eq_comp, hx a]
  obtain ⟨U,hc,hu⟩ := semi W stable
  let π := Submodule.projection _ _ hc
  have left (x : E) (hx : x ∈ W) : π x = x :=
    Submodule.projection_apply_left hc ⟨x,hx⟩
  have right (x : E) (hx : x ∈ U) : π x = 0 :=
    (Submodule.projection_apply_eq_zero_iff hc).mpr hx
  refine ⟨π, fun a z => (show π z ∈ W from
    Submodule.projection_apply_mem hc z) a, left, ?_⟩
  intro b z
  obtain ⟨u,hu',v,hv,rfl⟩ := Submodule.mem_sup.mp
    (show z ∈ W ⊔ U by rw [hc.sup_eq_top]; exact Submodule.mem_top)
  rw [map_add, map_add, map_add, left u hu', right v hv,
    left _ (stable b u hu'), right (q.T (1,b) v) (hu b v hv), add_zero, add_zero]

/-- The two slices may have different cobounding vectors. Add the invariant part of their
difference to the first vector. -/
theorem product_fixed (q : Period K (A × B) E) (s : SplitInvariants q)
    (x y : E) (hx : ∀ a, q.act (a,1) x = x) (hy : ∀ b, q.act (1,b) y = y) :
    ∀ g, q.act g (x + s.π (y-x)) = x + s.π (y-x) := by
  have left (a : A) : q.act (a,1) (x+s.π (y-x)) = x+s.π (y-x) := by
    rw [act_add, hx, s.fixed]
  have right (b : B) : q.act (1,b) (x+s.π (y-x)) = x+s.π (y-x) := by
    let δ := q.act (1,b) x - x
    have fixed (a : A) : q.T (a,1) δ = δ := by
      have hc : q.act (a,1) (q.act (1,b) x) = q.act (1,b) x := by
        rw [← act_mul, show (a,1) * (1,b) = ((1,b) : A × B) * (a,1) by simp, act_mul, hx]
      have eq := q.act_add (a,1) x δ
      rw [hx, show x + δ = q.act (1,b) x by unfold δ; abel, hc] at eq
      exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans eq.symm))
    have decomp : δ = (y-x) - q.T (1,b) (y-x) := by
      have h := hy b
      unfold act at h
      unfold δ act
      rw [map_sub, show q.b (1,b) = y - q.T (1,b) y by
        rw [eq_sub_iff_add_eq, add_comm]; exact h]
      abel
    have e := congrArg (fun z => s.π z) decomp
    change s.π δ = s.π ((y-x) - q.T (1,b) (y-x)) at e
    rw [s.retract δ fixed, map_sub, s.commute] at e
    rw [act_add, show q.act (1,b) x = x + δ by unfold δ; abel, e]
    abel
  rintro ⟨a,b⟩
  rw [show (a,b) = ((a,1) : A × B) * (1,b) by simp, q.act_mul, right, left]

/-- The set of indices represents all possible successive specializations
of one class with the same coefficient fiber. Each step consists of a map
to a boundary component followed by pullback along the gerbe. -/
structure Tree {I : Type*} (G : I → Type*) [∀ i, Group (G i)] (K E : Type*)
    [Field K] [AddCommGroup E] [Module K E] where
  arity : I → ℕ
  stable : ∀ i, 3 ≤ arity i
  period : ∀ i, Period K (G i) E
  divisor : I → Type
  left : ∀ i, divisor i → I
  right : ∀ i, divisor i → I
  balance : ∀ i d, arity (left i d) + arity (right i d) = arity i + 2
  component : ∀ i, divisor i → Type
  [group : ∀ i d, Group (component i d)]
  incl : ∀ i d, component i d →* G i
  gerbe : ∀ i d, (G (left i d) × G (right i d)) →* component i d
  onto : ∀ i d, Function.Surjective (gerbe i d)
  detect : ∀ i, 5 ≤ arity i →
    (∀ d, ((period i).pull (incl i d)).Principal) → (period i).Principal
  semi : ∀ i d, ((((period i).pull (incl i d)).pull (gerbe i d)).pull
    (MonoidHom.inr _ _)).SplitAction
  edge₁ : ∀ i d a z, (((period i).pull (incl i d)).pull (gerbe i d)).act (a,1) z =
    (period (left i d)).act a z
  edge₂ : ∀ i d b z, (((period i).pull (incl i d)).pull (gerbe i d)).act (1,b) z =
    (period (right i d)).act b z

attribute [instance] Tree.group

/-- Induction on arity using the family of boundary divisors. -/
theorem boundary [CharZero K] {I : Type*} {J : I → Type*} [∀ i, Group (J i)]
    (t : Tree J K E) (three : ∀ i, t.arity i = 3 → Finite (J i))
    (four : ∀ i, t.arity i = 4 → (t.period i).Principal) (i : I) :
    (t.period i).Principal := by
  suffices ∀ n : ℕ, ∀ j, t.arity j = n → (t.period j).Principal from this (t.arity i) i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro j hj
    have h₃ := t.stable j
    by_cases a : t.arity j = 3
    · letI := three j a
      exact (t.period j).finite_group
    by_cases b : t.arity j = 4
    · exact four j b
    apply t.detect j (by omega)
    intro d
    have bal := t.balance j d
    have hl := t.stable (t.left j d)
    have hr := t.stable (t.right j d)
    obtain ⟨x,hx⟩ := ((t.period _).principal_iff).mp
      (ih (t.arity (t.left j d)) (by omega) (t.left j d) rfl)
    obtain ⟨y,hy⟩ := ((t.period _).principal_iff).mp
      (ih (t.arity (t.right j d)) (by omega) (t.right j d) rfl)
    apply principal_of_surjective _ (t.gerbe j d) (t.onto j d)
    apply (principal_iff _).mpr
    obtain ⟨s⟩ := split_invariants _ (t.semi j d)
    refine ⟨_, product_fixed _ s x y ?_ ?_⟩
    · intro a; rw [t.edge₁, hx]
    · intro b; rw [t.edge₂, hy]

end LeanK6.PeriodMaps.Period