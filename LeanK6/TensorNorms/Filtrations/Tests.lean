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

public import LeanK6.TensorNorms.Filtrations.Angle
public import LeanK6.Divisibility.PartialTraces.ScalarLift

@[expose] public section

/-! # Scalar lifts and contraction of quotient representatives -/

noncomputable section
namespace LeanK6.Flag
open Matrix Module LeanK6.Orthogonal LeanK6.PartialTrace

variable {K X P B Y : Type*} [Field K] [Fintype P] [Fintype B] [DecidableEq B]
variable {G : Aux K X P} {q : Matrix B P K}

/-- Every operator annihilating ker q factors using any section of q. -/
theorem factor_through {i : Matrix P B K} (hi : q * i = 1)
    {T : Matrix P P K} (h : ∀ x, q *ᵥ x = 0 → T *ᵥ x = 0) :
    T * i * q = T := by
  classical
  apply Matrix.ext_of_mulVec_single
  intro j
  let x : P → K := Pi.single j (1 : K)
  have hz : q *ᵥ (i *ᵥ (q *ᵥ x) - x) = 0 := by
    rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec _ q i,hi,Matrix.one_mulVec, sub_self]
  have he := h _ hz
  rw [Matrix.mulVec_sub, sub_eq_zero] at he
  simpa only [Matrix.mulVec_mulVec, Matrix.mul_assoc] using he

omit [Fintype B] in
theorem lift_factor {i : Matrix P B K} (hi : q * i = 1)
    {T : Matrix P P K} {a : K} (h : q * T = a • q) :
    q * (T * i) = a • (1 : Matrix B B K) := by
  rw [← Matrix.mul_assoc,h,Matrix.smul_mul,hi]

variable [AddCommGroup Y] [Module K Y] {old new : Y → WithTop ℝ}

/-- The word with the exterior numerator restrictions is `Source`, and its contraction is
`Target`. Both have final quotient Y. The two `IsQuotient` laws identify the
valuations after bending with the quotient norms at the two stages. Within each stage
all representatives use a common auxiliary word. -/
structure Port (G : Aux K X P) (q : Matrix B P K) (old new : Y → WithTop ℝ) where
  Source : Type
  Target : Type
  [addSource : AddCommGroup Source]
  [addTarget : AddCommGroup Target]
  [mulSource : Module K Source]
  [mulTarget : Module K Target]
  left : Source →ₗ[K] Y
  right : Target →ₗ[K] Y
  reduce : Source →ₗ[K] Target
  square : ∀ u, right (reduce u) = left u
  label : G.Label
  pair : Source → Fin (G.size label) → Matrix P P K
  row : Target → Fin (G.size label) → K
  goodPair : ∀ u, G.goodPair label (pair u)
  goodRow : ∀ v, G.goodRow label (row v)
  zeroRow : G.row label 0 = ⊤
  sourceNorm : IsQuotient left (G.pair label ∘ pair) old
  targetNorm : IsQuotient right (G.row label ∘ row) new
  kills : ∀ u j x, q *ᵥ x = 0 → (pair u j) *ᵥ x = 0
  scalar : ∀ u j, q * pair u j = row (reduce u) j • q

variable {w : AddValuation K (WithTop ℝ)}

/-- The condition that every scalar lift has loss at least δ. -/
def Fails (G : Aux K X P) (q : Matrix B P K) (δ : ℝ) : Prop :=
  ∀ (j : G.Label) (S : Fin (G.size j) → Matrix P B K) (a : Fin (G.size j) → K),
    G.goodRow j a → G.goodPair j (fun y => S y * q) → a ≠ 0 →
    (∀ y, q * S y = a y • (1 : Matrix B B K)) →
    G.pair j (fun y => S y * q) + (δ : Value) ≤ G.row j a

/-- Under this lower bound on the loss, each contraction gains at least δ on the fixed
quotient. Choose the maximizing lift of a nonzero vector. Its row is nonzero, since it
still represents that vector after contraction. -/
theorem Port.gain_of_failure (J : Port G q old new) {i : Matrix P B K}
    (hi : q * i = 1) (hn : IsNorm w new) {δ : ℝ} (bad : Fails G q δ) :
    Gain (K := K) δ old new LinearMap.id := by
  intro y
  change (δ : Value) + old y ≤ new y
  by_cases hy : y = 0
  · rw [hy, hn.zero]
    exact le_top
  let := J.addSource
  let := J.addTarget
  let := J.mulSource
  let := J.mulTarget
  obtain ⟨u,hu,hv⟩ := (J.sourceNorm y).2
  have hcost : G.row J.label (J.row (J.reduce u)) ≤ new y := by
    have e := J.targetNorm.le (J.reduce u)
    rw [J.square,hu] at e
    exact e
  have hne : J.row (J.reduce u) ≠ 0 := by
    intro hz
    rw [hz,J.zeroRow] at hcost
    exact hy ((hn.top y).mp (top_unique hcost))
  have heq : (fun j => J.pair u j * i * q) = J.pair u :=
    funext fun j => factor_through hi (J.kills u j)
  have h := bad J.label (fun j => J.pair u j * i) _ (J.goodRow _) (by
    rw [heq]
    exact J.goodPair u) hne (fun j => lift_factor hi (J.scalar u j))
  change G.pair J.label (J.pair u) = old y at hv
  rw [heq,hv,add_comm] at h
  exact h.trans hcost

section Blocks

variable {Y : Type} [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
variable {old new : Y → WithTop ℝ}

/-- A switched flag cell and its common coarse exterior quotient. All six auxiliary types
are ordinary finite-presentation vector spaces. The real index is determined by the
two cell norms. -/
inductive IsCell (w : AddValuation K (WithTop ℝ)) (old new : Y → WithTop ℝ) :
    ℝ → Prop
  | byPullback {A B' T Z D R : Type}
      [AddCommGroup A] [Module K A] [AddCommGroup B'] [Module K B']
      [AddCommGroup T] [Module K T] [AddCommGroup Z] [Module K Z]
      [AddCommGroup D] [Module K D] [AddCommGroup R] [Module K R]
      [FiniteDimensional K T] [FiniteDimensional K B'] [FiniteDimensional K Z]
      [FiniteDimensional K D]
      {γ β : T → WithTop ℝ} {a b : Z → WithTop ℝ}
      {u : A →ₗ[K] T} {v : B' →ₗ[K] T} {p : T →ₗ[K] Z}
      (h : IsNorm w γ) (hβ : IsNorm w β)
      (hq : IsQuotient (u.coprod v) (sumNorm γ u v) β)
      (hv : Function.Injective v) (hk : LinearMap.range v = LinearMap.ker p)
      (ha : IsNorm w a) (hb : IsNorm w b)
      (hA : IsQuotient (p.comp u) (γ ∘ u) a) (hT : IsQuotient p γ b)
      (i : D →ₗ[K] T) (π : T →ₗ[K] R)
      (hi : Function.Injective (π.comp i)) (hπ : ∀ x, π (u x) = 0)
      (F : D →ₗ[K] Y) (s : D → WithTop ℝ) (hs : IsNorm w s) (hin : Gain 0 s γ i)
      (hro : IsQuotient F s old)
      (hrn : IsQuotient (F.comp (contract π i v)) (γ ∘ insertImage π i v) new) :
      IsCell w old new (volume w b - volume w a)

theorem IsCell.bound {e : ℝ} (C : IsCell w old new e) (ho : IsNorm w old) (hn : IsNorm w new)
    (B₀ : ScalarBalls w) (hw : Function.Surjective w) :
    volume w old - volume w new ≤ e := by
  cases C with
  | byPullback h hβ hq hv hk ha hb hA hT i π hi hπ F s hs hin hro hrn =>
    exact pullback_le_cell B₀ hw h hβ hq hv hk ha hb hA hT i π hi hπ F s hs hin ho hn hro hrn

omit [FiniteDimensional K Y] in
theorem IsCell.nonneg {e : ℝ} (C : IsCell w old new e)
    (B₀ : ScalarBalls w) (hw : Function.Surjective w) : 0 ≤ e := by
  cases C with
  | byPullback h hβ hq hv hk ha hb hA hT _ _ _ _ _ _ _ _ _ _ =>
    exact angle_nonnegative B₀ hw h hβ hq hv hk ha hb hA hT

end Blocks
end LeanK6.Flag
