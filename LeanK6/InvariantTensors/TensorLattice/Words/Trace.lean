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

public import LeanK6.InvariantTensors.TensorLattice.Words.Exhaustion
public import LeanK6.TensorNorms.TensorWords.Minimum
public import LeanK6.TensorNorms.ValuedFields.UltraIntegral
public import LeanK6.TensorNorms.TensorWords.LocalCase

@[expose] public section

noncomputable section
namespace LeanK6.Divisibility.SimpleWords
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.Simple LeanK6.Flag.TensorSlots LeanK6.TraceBounds.External
open LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open scoped Kronecker

attribute [local implicit_reducible] Letter.tensor Letter.empty State.contra State.sumWord
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
set_option maxRecDepth 4800

variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Ring H] [HopfAlgebra (Local p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (Local p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
    {N : ℕ}

local notation "K" => Local p

abbrev NormFamily (b : Basis ι (Local p) H) (hb : Fits b t) :=
  ∀ {U V}, Form b hb U → Form b hb V → Maps U V → WithTop ℝ

def TraceMinimum (r : NormFamily b hb) (N : ℕ) : Prop :=
  ∀ {U V} (u : Form b hb U) (v : Form b hb V) (x : Maps U V), x ≠ 0 →
    ∃ z, IsLeast {z | ∃ y : Maps V U, y ≠ 0 ∧ z + r v u y = ν p (trace (y.val * x.val))} z ∧
      r u v x ≤ z ∧ z ≤ (ν p (N : K) + ν p (N : K)) + r u v x

variable {U V : Letter.{0} t (read b)} {r : NormFamily b hb}
    (u : Form b hb U) (v : Form b hb V)

omit [DecidableEq ι] in
theorem trace_dual_inf (s : Maps U V → WithTop ℝ) (h : IsNorm (ν p) s)
    (e : Maps V U ≃ₗ[K] Dual K (Maps U V)) (he : ∀ x y, e x y = trace (x.val * y.val))
    (x : Maps V U) (hx : x ≠ 0) :
    IsLeast {z | ∃ y : Maps U V, y ≠ 0 ∧ z + s y = ν p (trace (y.val * x.val))}
      (Orthogonal.dual (ν p) s (e x)) := by
  have : Nontrivial ↥(Maps U V) := by
    by_contra hn
    apply hx
    apply e.injective
    apply LinearMap.ext
    intro y
    have hy : y = 0 := by
      by_contra h'
      exact hn ⟨y,0,h'⟩
    rw [hy,map_zero,map_zero]
  have h' := h.dual_inf (local_balls p) (ν_surjective p) (e x)
  simp_rw [he x,trace_mul_comm x.val] at h'
  exact h'

theorem trace_minimum (Q : Central b hb N) (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))) : TraceMinimum Q.r N := by
  obtain ⟨m,L,_,A,_⟩ := central_simples b hb hs
  intro U V u v x hx
  let e := (Classical.choice (A.split V)).perfect (Classical.choice (A.split U)) A
  have he : ∀ f g, e f g = trace (f.val * g.val) := fun _ _ => rfl
  have G := Q.gap v u e he
  refine ⟨_,trace_dual_inf _ (Q.norm v u) e he x hx,G.lower x,?_⟩
  rw [← LeanK6.AllWords.trace_gap_exponent p N]
  exact G.upper x

theorem TraceMinimum.gap (ht : TraceMinimum r N)
    (h : ∀ {U V} (u : Form b hb U) (v : Form b hb V), IsNorm (ν p) (r u v))
    (e : Maps V U ≃ₗ[K] Dual K (Maps U V)) (he : ∀ x y, e x y = trace (x.val * y.val)) :
    PairingGap (ν p) (r u v) (r v u) e (ν p ((N : K)^2)) := by
  suffices H : ∀ x : Maps V U, r v u x ≤ Orthogonal.dual (ν p) (r u v) (e x) ∧
      Orthogonal.dual (ν p) (r u v) (e x) ≤ ν p ((N : K)^2) + r v u x from
    ⟨fun x => (H x).1,fun x => (H x).2⟩
  intro x
  by_cases hx : x = 0
  · rw [hx,map_zero,(h v u).zero,((h u v).dual_norm (local_balls p) (ν_surjective p)).zero]
    simp
  obtain ⟨z,hz,lower,upper⟩ := ht v u x hx
  rw [(trace_dual_inf _ (h u v) e he x hx).unique hz,LeanK6.AllWords.trace_gap_exponent]
  exact ⟨lower,upper⟩

end LeanK6.Divisibility.SimpleWords
