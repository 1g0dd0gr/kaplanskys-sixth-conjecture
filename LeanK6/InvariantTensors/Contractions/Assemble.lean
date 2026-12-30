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

public import LeanK6.InvariantTensors.Contractions.Ports

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Multilinear invariants on the direct sum of all summands

`FFT` expresses invariants of the mixed action in terms of permutations. `Diagrams`
gives contractions for the corresponding matches of input and output ports.
-/

noncomputable section
namespace LeanK6.IntegralTensors.Orbit
open LeanK6.GroundField LeanK6.TracePairing Permutation MvPolynomial
variable {I J : Type*} (d : I → ℕ) (s t : J → List I)
    (p : ℕ) [hp : Fact p.Prime]
    (a : Coefficient d s t → PadicAlgCl p)

/-- Schur–Weyl duality for a product of general linear groups with retained permutations.
The mixed action is taken on each ordered list of operations. Degenerate blocks and
unbalanced restrictions may vanish. -/
def FFT : Prop :=
  ∀ (r : ℕ) (j : Fin r → J) (T : Slice d s t j → PadicAlgCl p),
    Invariant d s t j T →
    T = 0 ∨ ∃ (n : ℕ) (F : Frame n) (B : Placement d s t j F)
      (c : Fin n → PadicAlgCl p), B.reordered T = F.operator c

def Diagrams : Prop :=
  ∀ (r : ℕ) (j : Fin r → J) (n : ℕ) (F : Frame n)
    (B : Placement d s t j F) (i : Fin n),
    AtLeast (finiteValue p) 0 (B.contraction a i)

variable [Fintype J]

theorem block_bound
    (fft : FFT d s t p) (links : Diagrams d s t p a)
    {r : ℕ} (P : Ambient p (Coefficient d s t)) (hd : P.IsHomogeneous r)
    (hi : Fixed (action p d s t) P) (j : Fin r → J) :
    AtLeast (finiteValue p)
      (-((Fintype.card (Coefficient d s t) * (Nat.log p r + 1) : ℕ) : ℝ))
      (∑ v, piece d s t P j v * copies d s t a j v) := by
  have hv := finiteValue_normalized p
  have hu := finiteValue_nonarch p
  rcases fft r j _ (invariant_piece d s t P hd hi j) with hz | ⟨n,F,B,c,he⟩
  · left
    simp [hz]
  rw [B.evaluate a _ c he]
  have hb (b u : F.Word) : PolarEntry (finiteValue p)
      (Fintype.card (Coefficient d s t)) r (F.operator c b u) := by
    rw [← he]
    exact piece_entry d s t P j (B.mixed (u,b))
  have hc := F.lower hv hu c fun b u => (hb b u).lower hv
  apply Finset.sum_induction _ (AtLeast (finiteValue p) _) (hu _) (Or.inl rfl)
  exact fun i _ => multiply_integral hv
    (links r j n F B i) (hc i)

theorem homogeneous_bound
    (fft : FFT d s t p) (links : Diagrams d s t p a)
    {r : ℕ} (P : Ambient p (Coefficient d s t)) (hd : P.IsHomogeneous r)
    (hi : Fixed (action p d s t) P) :
    AtLeast (finiteValue p)
      (-((Fintype.card (Coefficient d s t) * (Nat.log p r + 1) : ℕ) : ℝ)) (atTuple p a P) := by
  rw [assemble d s t a P hd]
  apply Finset.sum_induction _ (AtLeast (finiteValue p) _) (finiteValue_nonarch p _) (Or.inl rfl)
  exact fun j _ => block_bound d s t p a fft links P hd hi j

theorem homogeneous_integral
    (fft : FFT d s t p) (links : Diagrams d s t p a)
    {r : ℕ} (P : Ambient p (Coefficient d s t)) (hd : P.IsHomogeneous r)
    (hi : Fixed (action p d s t) P) :
    AtLeast (finiteValue p) 0 (atTuple p a P) := by
  by_cases hz : atTuple p a P = 0
  · exact Or.inl hz
  right
  by_contra! hx
  obtain ⟨m,hm,hl⟩ := beats_log hp.out (Fintype.card (Coefficient d s t)) r (neg_pos.mpr hx)
  have hP : Fixed (action p d s t) (P^m) := fun g => by rw [map_pow,hi g]
  have hv := homogeneous_bound d s t p a fft links _ (hd.pow m) hP
  rw [map_pow,mul_comm r m] at hv
  have hu := hv.resolve_left (pow_ne_zero _ hz)
  rw [(finiteValue_normalized p).pow hz] at hu
  rw [mul_neg] at hl
  linarith

theorem all_invariants
    (fft : FFT d s t p) (links : Diagrams d s t p a)
    (P : Ambient p (Coefficient d s t)) (hi : Fixed (action p d s t) P) :
    AtLeast (finiteValue p) 0 (atTuple p a P) := by
  rw [← sum_homogeneousComponent P,map_sum]
  apply Finset.sum_induction _ (AtLeast (finiteValue p) 0) (finiteValue_nonarch p 0) (Or.inl rfl)
  exact fun m _ => homogeneous_integral d s t p a fft links _
    (homogeneousComponent_isHomogeneous m P) (fixed_piece p d s t hi m)

/-- Integrality for every polynomial invariant. -/
def InvariantValues : Prop :=
  ∀ P : Ambient p (Coefficient d s t), Fixed (action p d s t) P →
    AtLeast (finiteValue p) 0 (atTuple p a P)

omit [Fintype J] in
theorem values_exclude_constant (lift : ScalarLift p d s t a)
    (h : InvariantValues d s t p a) :
    ∀ P : Ambient p (Coefficient d s t), ¬ ∀ g, IsGauge d g →
      atTuple p (transformed d s t a g) P = (p : PadicAlgCl p)⁻¹ := by
  intro P hg
  obtain ⟨m,Q,hm,hQ,he⟩ := lift P _ hg
  have hi := h Q hQ
  rw [he] at hi
  have hn : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  apply inv_prime_not_integral (p := p)
  rw [local_iff]
  right
  have hu := hi.resolve_left (pow_ne_zero m (inv_ne_zero hn))
  rw [(finiteValue_normalized p).pow (inv_ne_zero hn)] at hu
  exact nonneg_of_mul_nonneg_right hu (Nat.cast_pos.mpr hm)

end LeanK6.IntegralTensors.Orbit
