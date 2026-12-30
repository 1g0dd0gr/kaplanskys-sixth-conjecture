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

public import LeanK6.TensorNorms.Filtrations.ProjectiveTensor
public import LeanK6.TensorNorms.Filtrations.PairingGap

@[expose] public section

/-!
# Uniform two-sided tensor comparison (§6.2)

The column maps, row contraction, trace identity, and bounds on the
operations give comparison constants independent of the dimensions.
-/

noncomputable section
namespace LeanK6.Orthogonal
open Module

universe u v
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
variable {w : AddValuation K (WithTop ℝ)} {s : V → WithTop ℝ}
open scoped TensorProduct
variable {W : Type*} [AddCommGroup W] [Module K W] {r : W → WithTop ℝ}
variable {α : (V ⊗[K] W) → WithTop ℝ}

/-- Translation by a finite real is invertible on the extended values. -/
theorem finite_shift (c : ℝ) (u v : WithTop ℝ) :
    u ≤ (c : WithTop ℝ) + v ↔ ((-c : ℝ) : WithTop ℝ) + u ≤ v := by
  constructor
  · intro h
    have h' := add_le_add_right h ((-c : ℝ) : WithTop ℝ)
    rwa [← add_assoc,← WithTop.coe_add,neg_add_cancel,WithTop.coe_zero,zero_add] at h'
  · intro h
    have h' := add_le_add_right h (c : WithTop ℝ)
    rwa [← add_assoc,← WithTop.coe_add,add_neg_cancel,WithTop.coe_zero,zero_add] at h'

/-- Lower comparison: only a pure-tensor estimate is required of the
ambient norm. -/
theorem projective_lower (hα : IsNorm w α) (c : WithTop ℝ)
    (hp : ∀ x y, s x + r y ≤ c + α (x ⊗ₜ[K] y))
    (z : V ⊗[K] W) : projective s r z ≤ c + α z := by
  apply csSup_le (projective_nonempty _ _ _)
  rintro t ⟨n,x,y,rfl,ht⟩
  exact hα.sum_shift fun i _ => (ht i).trans (hp _ _)

/-- Products of covectors give the upper comparison with a single additive constant. -/
theorem projective_upper [FiniteDimensional K V] [FiniteDimensional K W]
    (h : IsNorm w s) (k : IsNorm w r) (B : ScalarBalls w)
    (hw : Function.Surjective w) (c : ℝ)
    (ht : ∀ (f : Dual K V) (g : Dual K W) (z : V ⊗[K] W),
      (dual w s f + dual w r g) + α z ≤ (c : WithTop ℝ) +
        w (TensorProduct.dualDistrib K V W (f ⊗ₜ[K] g) z))
    (z : V ⊗[K] W) : α z ≤ (c : WithTop ℝ) + projective s r z := by
  rw [finite_shift,h.projective_test k B hw]
  intro f g
  rw [add_left_comm]
  exact (finite_shift _ _ _).mp (ht f g z)

variable {A D X Y : Type*} [AddCommGroup A] [Module K A] [AddCommGroup D] [Module K D]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    {a : A → WithTop ℝ} {d : D → WithTop ℝ} {m : X → WithTop ℝ} {n : Y → WithTop ℝ}
    {e : X ≃ₗ[K] Dual K A} {g : Y ≃ₗ[K] Dual K D} {u v : ℝ}
    [FiniteDimensional K A] [FiniteDimensional K D]
    [FiniteDimensional K V] [FiniteDimensional K W]

/-- Each row determines a covector by pairing against the embedded columns. -/
def row (e : X ≃ₗ[K] Dual K A) (j : V →ₗ[K] A) (x : X) : Dual K V := (e x).comp j

/-- The two trace gaps and the injective column maps provide trace liftings. The
evaluation bound for the row contraction then gives the projective estimate. -/
theorem PairingGap.upper_tensor (G : PairingGap w a m e u) (H : PairingGap w d n g v)
    (ha : IsNorm w a) (hd : IsNorm w d) (B : ScalarBalls w) (hw : Function.Surjective w)
    (j : V →ₗ[K] A) (k : W →ₗ[K] D) (hj : Function.Injective j) (hk : Function.Injective k)
    (c : ℝ) (ht : ∀ x y (z : V ⊗[K] W),
      (m x + n y) + α z ≤ (c : WithTop ℝ) +
        w (TensorProduct.dualDistrib K V W (row e j x ⊗ₜ[K] row g k y) z))
    (z : V ⊗[K] W) :
    α z ≤ ((u+v+c : ℝ) : WithTop ℝ) + projective (a ∘ j) (d ∘ k) z := by
  obtain ⟨L,hL,hl⟩ := G.rows ha B hw j hj
  obtain ⟨R,hR,hr⟩ := H.rows hd B hw k hk
  apply projective_upper (ha.pullback j hj) (hd.pullback k hk) B hw (u+v+c) _ z
  intro f f' z'
  have hf : row e j (L f) = f := LinearMap.ext (hL f)
  have hf' : row g k (R f') = f' := LinearMap.ext (hR f')
  have he := ht (L f) (R f') z'
  rw [hf,hf'] at he
  apply (add_le_add_left (add_le_add (hl f).2 (hr f').2) (α z')).trans
  rw [add_add_add_comm,WithTop.coe_add,WithTop.coe_add,
    add_assoc ((u : WithTop ℝ) + v),add_assoc ((u : WithTop ℝ) + v)]
  exact add_le_add_right he _

variable {C E : Type*} [AddCommGroup C] [Module K C] [AddCommGroup E] [Module K E]
    [FiniteDimensional K C] {q : C → WithTop ℝ} {l : E → WithTop ℝ}
    {ev : E ≃ₗ[K] Dual K C} {γ : WithTop ℝ}

/-- The pure-column cost is c₁, the row contraction costs c₂, and the pairing losses are u
and v. The two uniform comparisons use the lower pairing inequality, the pullback
along p and the trace identity involving M. -/
theorem PairingGap.tensor_comparison (G : PairingGap w a m e u)
    (H : PairingGap w d n g v) (T : PairingGap w q l ev γ)
    (ha : IsNorm w a) (hd : IsNorm w d) (hq : IsNorm w q)
    (B : ScalarBalls w) (hw : Function.Surjective w)
    (j : V →ₗ[K] A) (k : W →ₗ[K] D) (p : (V ⊗[K] W) →ₗ[K] C)
    (hj : Function.Injective j) (hk : Function.Injective k) (hp : Function.Injective p)
    (M : X → Y → E) (c₁ c₂ : ℝ)
    (hc : ∀ x y, ((-c₁ : ℝ) : WithTop ℝ) + (a (j x) + d (k y)) ≤ q (p (x ⊗ₜ[K] y)))
    (hM : ∀ x y, ((-c₂ : ℝ) : WithTop ℝ) + (m x + n y) ≤ l (M x y))
    (he : ∀ x y (z : V ⊗[K] W), ev (M x y) (p z) =
      TensorProduct.dualDistrib K V W (row e j x ⊗ₜ[K] row g k y) z)
    (z : V ⊗[K] W) :
    projective (a ∘ j) (d ∘ k) z ≤ (c₁ : WithTop ℝ) + q (p z) ∧
      q (p z) ≤ ((u+v+c₂ : ℝ) : WithTop ℝ) + projective (a ∘ j) (d ∘ k) z := by
  constructor
  · exact projective_lower (hq.pullback p hp) (c₁ : WithTop ℝ)
      (fun x y => (finite_shift _ _ _).mpr (hc x y)) z
  · apply G.upper_tensor (α := q ∘ p) H ha hd B hw j k hj hk c₂ _ z
    intro x y z'
    rw [← he,finite_shift,← add_assoc]
    exact (add_le_add_left (hM x y) _).trans (T.evaluate hq B hw _ _)

/-- A common nonnegative constant depends only on the two structural
costs and two trace losses, and never on the dimensions. -/
def commonCost (u v c₁ c₂ : ℝ) : ℝ := max 0 (max c₁ (u + v + c₂))

theorem commonCost_nonneg (u v c₁ c₂ : ℝ) : 0 ≤ commonCost u v c₁ c₂ := le_max_left _ _

theorem commonCost_bound {c₁ c₂ : ℝ} {S R : WithTop ℝ}
    (h : S ≤ (c₁ : WithTop ℝ) + R ∧ R ≤ ((u+v+c₂ : ℝ) : WithTop ℝ) + S) :
    S ≤ (commonCost u v c₁ c₂ : WithTop ℝ) + R ∧
      R ≤ (commonCost u v c₁ c₂ : WithTop ℝ) + S := by
  have h₁ : c₁ ≤ commonCost u v c₁ c₂ := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : u+v+c₂ ≤ commonCost u v c₁ c₂ := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨h.1.trans (add_le_add_left (WithTop.coe_le_coe.mpr h₁) _),
    h.2.trans (add_le_add_left (WithTop.coe_le_coe.mpr h₂) _)⟩

end LeanK6.Orthogonal
