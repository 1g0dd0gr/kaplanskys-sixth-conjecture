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

public import LeanK6.TensorNorms.Filtrations.Tests
public import LeanK6.TensorNorms.Filtrations.ProjectiveTensor

@[expose] public section

/-!
# Exact sequences of cells and their mean determinant values
-/

noncomputable section
namespace LeanK6.Flag
open LeanK6.Orthogonal Module

variable {K : Type*} [Field K] {w : AddValuation K (WithTop ℝ)}
variable {C : ℝ}

/-- The reference norm in the application is induced by the product
across the single cut. -/
structure Packet (w : AddValuation K (WithTop ℝ)) where
  V : Type
  [add : AddCommGroup V]
  [mod : Module K V]
  [finite : FiniteDimensional K V]
  act : V → WithTop ℝ
  ref : V → WithTop ℝ
  law : IsNorm w act
  base : IsNorm w ref

attribute [instance] Packet.add Packet.mod Packet.finite

namespace Packet

variable {P A B : Packet w}

def rank (P : Packet w) : ℝ := finrank K P.V
def mass (P : Packet w) : ℝ := volume w P.act - volume w P.ref
def score (P : Packet w) : ℝ := P.mass / P.rank

end Packet

theorem DetLine.score (balls : ScalarBalls w) (full : Function.Surjective w)
    (P : Packet w) {x : DetLine.Line K P.V} (hx : x ≠ 0) :
    P.score = (DetLine.value w P.act x - DetLine.value w P.ref x) / (finrank K P.V : ℝ) := by
  rw [DetLine.value_difference balls full P.law P.base hx]
  rfl

namespace Packet

variable {P A B : Packet w}

theorem rank_nonneg (P : Packet w) : 0 ≤ P.rank := Nat.cast_nonneg _

theorem mass_of_zero (hr : P.rank = 0) : P.mass = 0 := by
  have hz : finrank K P.V = 0 := Nat.cast_eq_zero.mp hr
  have := Module.finrank_zero_iff.mp hz
  have h : P.act = P.ref := by
    funext x
    rw [Subsingleton.elim x 0,P.law.zero,P.base.zero]
  rw [mass,h,sub_self]

theorem weighted (P : Packet w) : P.rank * P.score = P.mass := by
  by_cases h : P.rank = 0
  · rw [h,zero_mul,mass_of_zero h]
  exact mul_div_cancel₀ _ h

/-- Both estimates cost the same C, written with plus and a signed
finite constant to allow a norm value of infinity. -/
def Close (C : ℝ) (P : Packet w) : Prop :=
  Gain (K := K) (-C) P.ref P.act LinearMap.id ∧
  Gain (K := K) (-C) P.act P.ref LinearMap.id

theorem Close.score_bound (h : P.Close C) (balls : ScalarBalls w)
    (full : Function.Surjective w) (hC : 0 ≤ C) :
    -C ≤ P.score ∧ P.score ≤ C := by
  rcases P.rank_nonneg.eq_or_lt with h₀|hp
  · simpa [score,← h₀] using And.intro (neg_nonpos.mpr hC) hC
  have hx := DetLine.wedge_ne (finBasis K P.V)
  have h₁ := DetLine.shift balls full P.law P.base hx (-C) h.1
  have h₂ := DetLine.shift balls full P.base P.law hx (-C) h.2
  change 0 < (finrank K P.V : ℝ) at hp
  rw [DetLine.score balls full P hx,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [h₁,h₂]

/-- Restriction and quotient with respect to the same pair of norms. -/
structure Cut (P A B : Packet w) where
  i : A.V →ₗ[K] P.V
  p : P.V →ₗ[K] B.V
  injective : Function.Injective i
  exact : LinearMap.range i = LinearMap.ker p
  sub : P.act ∘ i = A.act
  sub' : P.ref ∘ i = A.ref
  quot : IsQuotient p P.act B.act
  quot' : IsQuotient p P.ref B.ref

theorem Cut.rank_eq (d : Cut P A B) (balls : ScalarBalls w)
    (full : Function.Surjective w) : P.rank = A.rank + B.rank := by
  obtain ⟨g,hg,-⟩ := P.law.splitting balls full _ d.quot
  have he := (splitEquiv _ _ hg).finrank_eq
  rw [finrank_prod,← d.exact,LinearMap.finrank_range_of_inj d.injective] at he
  unfold rank
  exact_mod_cast he.symm

theorem Cut.mass_eq (d : Cut P A B) (balls : ScalarBalls w)
    (full : Function.Surjective w) : P.mass = A.mass + B.mass := by
  have he := volume_exact_of_injection balls full P.law P.base B.law B.base
    d.quot d.quot' d.i d.injective d.exact
  rw [d.sub,d.sub'] at he
  exact he

theorem Cut.close (d : Cut P A B) (h : P.Close C) : A.Close C ∧ B.Close C := by
  constructor
  · unfold Close
    rw [← d.sub, ← d.sub']
    exact ⟨h.1.restrict d.i d.i (fun _ => rfl),h.2.restrict d.i d.i (fun _ => rfl)⟩
  · exact ⟨h.1.quotient d.quot' d.quot (fun _ => rfl),
      h.2.quotient d.quot d.quot' (fun _ => rfl)⟩

/-- A filtration records the multiset of its cells. Two equal cells
need not represent the same occurrence. -/
inductive Refines : Packet w → Multiset (Packet w) → Prop
  | leaf (P : Packet w) : Refines P {P}
  | split {P A B : Packet w} {s t : Multiset (Packet w)}
      (d : Cut P A B) (l : Refines A s) (r : Refines B t) : Refines P (s+t)

variable {L : Multiset (Packet w)}

theorem Refines.close (h : Refines P L) (hp : P.Close C) :
    ∀ X ∈ L, X.Close C := by
  induction h with
  | leaf P => simpa using hp
  | split d _ _ ih jh =>
    exact fun X hX => (Multiset.mem_add.mp hX).elim
      (ih (d.close hp).1 X) (jh (d.close hp).2 X)

theorem Refines.sum (h : Refines P L) (balls : ScalarBalls w)
    (full : Function.Surjective w) :
    (L.map rank).sum = P.rank ∧ (L.map mass).sum = P.mass := by
  induction h with
  | leaf P => simp
  | split d _ _ ih jh =>
    simp only [Multiset.map_add,Multiset.sum_add,ih.1,ih.2,jh.1,jh.2]
    exact ⟨(d.rank_eq balls full).symm,(d.mass_eq balls full).symm⟩

theorem Refines.labeled {I : Type*} [Fintype I] {f : I → Packet w}
    (h : Refines P (Finset.univ.val.map f)) (balls : ScalarBalls w)
    (full : Function.Surjective w) :
    (∑ i, (f i).rank) = P.rank ∧ (∑ i, (f i).mass) = P.mass := by
  have he := h.sum balls full
  rw [Multiset.map_map,Multiset.map_map] at he
  exact he

/-- Both orders on a cell induce the same reference norm after transport, even when the
ambient norms differ. -/
structure Aligned (A B : Packet w) where
  e : A.V ≃ₗ[K] B.V
  same : ∀ x, B.ref (e x) = A.ref x

theorem Aligned.rank_eq (s : Aligned A B) : A.rank = B.rank := by
  unfold rank
  exact congrArg Nat.cast s.e.finrank_eq

theorem Aligned.new_mass (s : Aligned A B) (balls : ScalarBalls w)
    (full : Function.Surjective w) :
    B.mass = volume w (B.act ∘ s.e) - volume w A.ref :=
  volume_equiv balls full (B.law.pullback s.e.toLinearMap s.e.injective) A.base
    s.e (fun _ => rfl) s.same

end Packet

variable {c : ℝ}

variable {Y : Type} [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

/-- The ambient projection contributes a single loss. It takes the numerator of the chosen
sequence of refinements into the T-restricted numerator and induces the identity on
the quotients. -/
inductive Projectable (w : AddValuation K (WithTop ℝ))
    (c : ℝ) (s t : Y → WithTop ℝ) : Prop
  | bySquare {V : Type} [AddCommGroup V] [Module K V]
      {a : V → WithTop ℝ} (ha : IsNorm w a) (P Q : Submodule K V)
      (i : P →ₗ[K] Y) (j : Q →ₗ[K] Y)
      (source : IsQuotient i (fun x : P => a x) s)
      (target : IsQuotient j (fun x : Q => a x) t)
      (f : V →ₗ[K] V) (bound : Gain (-c) a a f)
      (preserves : ∀ x : P, f x ∈ Q)
      (fixed : ∀ x : P, j ⟨f x,preserves x⟩ = i x) : Projectable w c s t

omit [FiniteDimensional K Y] in
theorem Projectable.gain {s r : Y → WithTop ℝ} (A : Projectable w c s r) :
    Gain (K := K) (-c) s r LinearMap.id := by
  cases A with
  | bySquare _ P Q i j source target f bound preserves fixed =>
    exact bound.subquotient P Q i j source target preserves fixed

end LeanK6.Flag
