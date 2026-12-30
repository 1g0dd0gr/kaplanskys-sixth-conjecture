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

public import LeanK6.TensorNorms.Filtrations.PairingGap
public import LeanK6.TensorNorms.ValuedFields.UltraIntegral

@[expose] public section

/-!
# Simultaneous pairing norms after passage to the limit (§5.4)

At each finite stage the matrices are over the p-adic algebraic closure.
Integrality of N² times the inverse suffices to pass to a common limit
field for all pairs. Applying this result to the category requires stage
matrices and an identification of the limiting pairing with the trace
pairing by a ribbon equivalence.
-/

noncomputable section
namespace LeanK6.IntegralTensors
open Filter Module LeanK6.Ultra LeanK6.GroundField LeanK6.Orthogonal

variable {K V W ι κ : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]

/-- A perfect pairing and its inverse directly from the two matrix identities. -/
theorem pairing_of_matrices (b : Basis ι K V) (c : Basis κ K W)
    (P : Matrix ι κ K) (Q : Matrix κ ι K) (hp : P * Q = 1) (hq : Q * P = 1) :
    ∃ e : W ≃ₗ[K] Dual K V,
      (∀ i j, e (c j) (b i) = P i j) ∧ (∀ j i, c.repr (e.symm (b.dualBasis i)) j = Q j i) := by
  let F := Matrix.toLin c b.dualBasis P
  let G := Matrix.toLin b.dualBasis c Q
  have hf : F.comp G = LinearMap.id := by
    change (Matrix.toLin c b.dualBasis P).comp (Matrix.toLin b.dualBasis c Q) = _
    rw [← Matrix.toLin_mul, hp, Matrix.toLin_one]
  have hg : G.comp F = LinearMap.id := by
    change (Matrix.toLin b.dualBasis c Q).comp (Matrix.toLin c b.dualBasis P) = _
    rw [← Matrix.toLin_mul, hq, Matrix.toLin_one]
  refine ⟨LinearEquiv.ofLinearMap F G hf hg,?_,?_⟩
  · intro i j
    have h := congrArg (fun M => M i j) (LinearMap.toMatrix_toLin c b.dualBasis P)
    simpa only [LinearMap.toMatrix_apply,Basis.dualBasis_repr] using! h
  · intro j i
    have h := congrArg (fun M => M j i) (LinearMap.toMatrix_toLin b.dualBasis c Q)
    simpa only [LinearMap.toMatrix_apply] using! h

variable (p : ℕ) [Fact p.Prime] (N : ℕ)

def integralSequence (y : ℕ → PadicAlgCl p)
    (hy : ∀ᶠ n in atTop, 0 ≤ localValue p (y n)) : bounded (PadicAlgCl p) :=
  ⟨y,bounded_of_local p (hy.filter_mono Nat.hyperfilter_le_atTop)⟩

theorem scaledBounded (hN : N ≠ 0) (y : ℕ → PadicAlgCl p)
    (hy : ∀ᶠ n in atTop, 0 ≤ localValue p ((N : PadicAlgCl p)^2 * y n)) :
    y ∈ bounded (PadicAlgCl p) := by
  let z := integralSequence p (fun n => (N : PadicAlgCl p)^2 * y n) hy
  let t := constant _ ((N : PadicAlgCl p)^2)⁻¹ * z
  have ht : t.val = y := by
    funext n
    exact inv_mul_cancel_left₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hN)) _
  rw [←ht]
  exact t.property

structure PairSequence (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] where
  P : ℕ → Matrix ι κ (PadicAlgCl p)
  Q : ℕ → Matrix κ ι (PadicAlgCl p)
  inverse : ∀ᶠ n in atTop, P n * Q n = 1 ∧ Q n * P n = 1
  direct : ∀ i j, ∀ᶠ n in atTop, 0 ≤ localValue p (P n i j)
  scaled : ∀ j i, ∀ᶠ n in atTop, 0 ≤ localValue p ((N : PadicAlgCl p)^2 * Q n j i)

namespace PairSequence
variable {p N} (s : PairSequence p N ι κ)

def A : Matrix ι κ (bounded (PadicAlgCl p)) :=
  Matrix.of fun i j => integralSequence p (fun n => s.P n i j) (s.direct i j)

def B (hN : N ≠ 0) : Matrix κ ι (bounded (PadicAlgCl p)) :=
  Matrix.of fun j i => ⟨fun n => s.Q n j i,scaledBounded p N hN _ (s.scaled j i)⟩

theorem limiting_gap (hN : N ≠ 0) {X Y : Type*}
    [AddCommGroup X] [Module (Local p) X] [AddCommGroup Y] [Module (Local p) Y]
    (b : Basis ι (Local p) X) (c : Basis κ (Local p) Y) :
    ∃ e : Y ≃ₗ[Local p] Dual (Local p) X,
      (∀ i j, e (c j) (b i) = reduce _ (s.A i j)) ∧
      (∀ j i, c.repr (e.symm (b.dualBasis i)) j = reduce _ (s.B hN j i)) ∧
      PairingGap (ν p) (coordNorm (ν p) b) (coordNorm (ν p) c) e
        (ν p (N : Local p) + ν p (N : Local p)) := by
  have hinv := change_inverse p s.A (s.B hN) s.inverse
  obtain ⟨e,he,he'⟩ := pairing_of_matrices b c _ _ hinv.1 hinv.2
  refine ⟨e,he,he',?_⟩
  apply (coordinate _ b).square_gap (coordinate _ c) e (N : Local p)
  · intro j i
    rw [he,Matrix.map_apply]
    exact le_ν_reduce p _ 0 ((s.direct i j).filter_mono Nat.hyperfilter_le_atTop)
  · intro i j
    rw [he',Matrix.map_apply,← map_natCast (reduce (PadicAlgCl p)) N,
      ← map_pow, ← map_mul]
    apply le_ν_reduce
    filter_upwards [(s.scaled j i).filter_mono Nat.hyperfilter_le_atTop] with n hn
    rw [← atIndex_apply, map_mul, map_pow, map_natCast]
    exact hn


/-- Identifying only the direct matrix with the trace suffices. There is
no extra compatibility assumption on the inverse matrix after reduction. -/
theorem gap_for_trace (hN : N ≠ 0) {X Y : Type*}
    [AddCommGroup X] [Module (Local p) X] [AddCommGroup Y] [Module (Local p) Y]
    (b : Basis ι (Local p) X) (c : Basis κ (Local p) Y)
    (e : Y ≃ₗ[Local p] Dual (Local p) X)
    (he : ∀ i j, e (c j) (b i) = reduce _ (s.A i j)) :
    PairingGap (ν p) (coordNorm (ν p) b) (coordNorm (ν p) c) e
      (ν p (N : Local p) + ν p (N : Local p)) := by
  obtain ⟨e',he',_,hg⟩ := s.limiting_gap hN b c
  have heq : e.toLinearMap = e'.toLinearMap := by
    apply c.ext
    intro j
    apply b.ext
    intro i
    exact (he i j).trans (he' i j).symm
  have heq' : e = e' := LinearEquiv.ext fun y => LinearMap.congr_fun heq y
  rwa [heq']

end PairSequence

section Structural
variable {p} {X Y Z : Type*}
    [AddCommGroup X] [Module (Local p) X] [AddCommGroup Y] [Module (Local p) Y]
    [AddCommGroup Z] [Module (Local p) Z] {I J T : Type*} [Finite I] [Finite J] [Finite T]

/-- Integral coefficients in the varying lattice bases are the only
estimates required once the fixed equivalence identifies the limit maps. -/
def LiftIntegral (p : ℕ) [Fact p.Prime] (x : Local p) : Prop :=
  ∃ (y : ℕ → PadicAlgCl p) (hy : ∀ᶠ n in atTop, 0 ≤ localValue p (y n)),
    x = reduce _ (integralSequence p y hy)

theorem LiftIntegral.le {x : Local p} (h : LiftIntegral p x) : 0 ≤ ν p x := by
  obtain ⟨y,hy,rfl⟩ := h
  exact le_ν_reduce p _ _ (hy.filter_mono Nat.hyperfilter_le_atTop)

theorem limit_linear (b : Basis I (Local p) X) (c : Basis J (Local p) Y)
    (f : X →ₗ[Local p] Y) (h : ∀ i j, LiftIntegral p (c.repr (f (b i)) j)) (x : X) :
    coordNorm (ν p) b x ≤ coordNorm (ν p) c (f x) :=
  (coordinate _ b).contraction (coordinate _ c).norm f
    (fun i => (coordinate _ c _ _).mpr (fun j => (h i j).le)) x

theorem limit_bilinear (b : Basis I (Local p) X) (c : Basis J (Local p) Y)
    (d : Basis T (Local p) Z) (f : X →ₗ[Local p] Y →ₗ[Local p] Z)
    (h : ∀ i j t, LiftIntegral p (d.repr (f (b i) (c j)) t)) (x : X) (y : Y) :
    coordNorm (ν p) b x + coordNorm (ν p) c y ≤ coordNorm (ν p) d (f x y) := by
  apply (coordinate _ c).map_estimate (coordinate _ d).norm (f x) _ _ y
  intro j
  exact limit_linear b d (f.flip (c j)) (fun i t => h i j t) x

end Structural
end LeanK6.IntegralTensors
