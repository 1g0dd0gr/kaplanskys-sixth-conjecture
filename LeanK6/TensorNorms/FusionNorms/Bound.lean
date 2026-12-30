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

public import LeanK6.TensorNorms.WordNorms.Bound
public import LeanK6.TensorNorms.ValuedFields.UltraIntegral
public import LeanK6.TensorNorms.Filtrations.PairingGap
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

/-!
# Coordinate bounds for composition, tensor products and trace in K
-/


noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 4900
namespace LeanK6.Power.Half.Double.Fus
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open scoped Kronecker

namespace Central
variable {p : ℕ} [Fact p.Prime] {X Y Z W : Type}

def Bound (t : WithTop ℝ) (M : Matrix Y X (Local p)) : Prop :=
  ∀ i j, t ≤ ν p (M i j)

namespace Bound
variable {M : Matrix Y X (Local p)} {s t : WithTop ℝ}

theorem mono (h : Bound t M) (l : s ≤ t) : Bound s M :=
  fun i j => l.trans (h i j)

theorem mul [Fintype X] {N : Matrix X Z (Local p)} (h : Bound t M) (k : Bound s N) :
    Bound (t+s) (M*N) := by
  intro i j
  rw [Matrix.mul_apply]
  refine value_sum fun a _ => ?_
  rw [AddValuation.map_mul]
  exact add_le_add (h i a) (k a j)

theorem tensor {N : Matrix W Z (Local p)} (h : Bound t M) (k : Bound s N) :
    Bound (t+s) (M ⊗ₖ N) := by
  rintro ⟨i,i'⟩ ⟨j,j'⟩
  rw [Matrix.kroneckerMap_apply,AddValuation.map_mul]
  exact add_le_add (h i j) (k i' j')

theorem sum {I : Type} {s : Finset I} {f : I → Matrix Y X (Local p)}
    (h : ∀ i ∈ s, Bound t (f i)) : Bound t (∑ i ∈ s, f i) := by
  intro i j
  rw [Matrix.sum_apply]
  exact value_sum fun a ha => h a ha i j

theorem trace [Fintype X] {a : Matrix X X (Local p)} (h : Bound t a) :
    t ≤ ν p (Matrix.trace a) := by
  rw [Matrix.trace]
  exact value_sum fun i _ => h i i

theorem one [DecidableEq X] : Bound 0 (1 : Matrix X X (Local p)) := by
  intro i j
  rw [Matrix.one_apply]
  split <;> simp

theorem zero : Bound t (0 : Matrix X Y (Local p)) := by
  intro i j
  simp

end Bound

variable {I : Type} [Fintype I] {V : Type} [AddCommGroup V] [Module (Local p) V]

def chartPrice (f : V →ₗ[Local p] (I → Local p)) (x : V) : WithTop ℝ :=
  coordNorm (ν p) (Pi.basisFun (Local p) I) (f x)

theorem chart_le (f : V →ₗ[Local p] (I → Local p)) (x : V) (t : WithTop ℝ) :
    t ≤ chartPrice f x ↔ ∀ i, t ≤ ν p (f x i) := by
  simpa only [chartPrice,Pi.basisFun_repr] using
    coordinate (ν p) (Pi.basisFun (Local p) I) (f x) t

theorem chart_norm (f : V →ₗ[Local p] (I → Local p)) (hf : Function.Injective f) :
    IsNorm (ν p) (chartPrice f) :=
  (coordinate (ν p) (Pi.basisFun (Local p) I)).norm.pullback f hf

/-- Choosing a basis orthonormal for the restricted entry norm makes the two tests
equivalent on each Hom space, including in dimension zero. -/
theorem block_basis [Fintype X] [Fintype Y] (P : Submodule (Local p) (Matrix Y X (Local p))) :
    ∃ B : Basis (Fin (finrank (Local p) P)) (Local p) P,
      ∀ (f : P) (a : WithTop ℝ), Bound a f.val ↔ ∀ k, a ≤ ν p (B.repr f k) := by
  let e : P →ₗ[Local p] (Y × X → Local p) :=
    { toFun := fun f x => f.val x.1 x.2
      map_add' := by intro f g; rfl
      map_smul' := by intro c f; rfl }
  have he : Function.Injective e := by
    intro f g h
    apply Subtype.ext
    ext i j
    exact congrFun h (i,j)
  obtain ⟨B,hB⟩ := (chart_norm e he).basis (local_balls p) (ν_surjective p)
  refine ⟨B, fun f a => ?_⟩
  rw [← hB, chart_le]
  exact ⟨fun h x => h _ _, fun h i j => h (i,j)⟩

theorem distance [FiniteDimensional (Local p) V] [Fintype X] [Fintype Y]
    {s : V → WithTop ℝ} (hs : IsNorm (ν p) s) (f : V →ₗ[Local p] Matrix Y X (Local p))
    (hf : Function.Injective f) :
    ∃ C : ℝ, ∀ x, Bound (((-C : ℝ) : WithTop ℝ) + s x) (f x) := by
  let g : V →ₗ[Local p] (Y × X → Local p) :=
    { toFun := fun x a => f x a.1 a.2
      map_add' := by intro x y; ext a; simp
      map_smul' := by intro c x; ext a; simp }
  have hg : Function.Injective g := by
    intro x y h
    apply hf
    ext i j
    exact congrFun h (i,j)
  obtain ⟨c,_,h⟩ := hs.bounded_distance (local_balls p) (ν_surjective p) (chart_norm g hg)
  refine ⟨c,fun x i j => ?_⟩
  have h' := add_le_add_right (h x).1 ((-c : ℝ) : WithTop ℝ)
  rw [← add_assoc,← WithTop.coe_add,neg_add_cancel,WithTop.coe_zero,zero_add] at h'
  exact (chart_le g x _).mp h' (i,j)

theorem common_lower (f : I → WithTop ℝ) : ∃ c : ℝ, ∀ i, ((-c : ℝ) : WithTop ℝ) ≤ f i := by
  obtain ⟨c,hc⟩ := (Set.finite_range (fun i => (f i).untopD 0)).bddBelow
  refine ⟨-c,fun i => ?_⟩
  rw [neg_neg]
  have h := hc (Set.mem_range_self i)
  cases e : f i using WithTop.recTopCoe with
  | top => exact le_top
  | coe v =>
    rw [e] at h
    exact WithTop.coe_le_coe.mpr h

end Central
end LeanK6.Power.Half.Double.Fus
