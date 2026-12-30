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

public import LeanK6.InvariantTensors.Contractions.Valuation
public import LeanK6.InvariantTensors.Contractions.Units
public import LeanK6.Algebra.FieldTransport

@[expose] public section

/-!
# Diagonal expansion by meridians (§5.2)

The geometric input is a diagram with marked cables whose value on simple summands is
multilinear in the eigenvalues placed on those cables. Evaluation on the unit
projectors recovers the contraction up to the stated structural factors, and
evaluation on meridians gives coupon-free links. Multilinearity gives the expansion as
a weighted sum.
-/

noncomputable section
namespace LeanK6.IntegralTensors

variable {K : Type*} [Field K] {N b : ℕ}

structure ModularRow (K : Type*) [Field K] (N : ℕ) (n : ℕ) where
  S : Matrix (Fin n) (Fin n) K
  unitLabel : Fin n
  dual : Equiv.Perm (Fin n)
  dual_unit : dual unitLabel = unitLabel
  dim : Fin n → ℕ
  nonzero : ∀ j, dim j ≠ 0
  dim_unit : dim unitLabel = 1
  row : ∀ i, S unitLabel i = (dim i : K)
  square : ∀ j, (S ^ 2) unitLabel j =
    if unitLabel = dual j then (N : K)^2 else 0

namespace ModularRow
variable {n : ℕ} (R : ModularRow K N n)

def projector (j : Fin n) : K := if j = R.unitLabel then 1 else 0

def meridian (i j : Fin n) : K := R.S i j / (R.dim j : K)

/-- The row of the Hopf-link square gives the meridian formula on
every simple summand, including the empty cable. -/
theorem project (j : Fin n) :
    (N : K)^2 * R.projector j = ∑ i, (R.dim i : K) * R.meridian i j := by
  simp only [meridian,div_eq_mul_inv,← mul_assoc, ← Finset.sum_mul,← R.row]
  rw [← Matrix.mul_apply,← sq,R.square, R.row]
  have hd : R.unitLabel = R.dual j ↔ j = R.unitLabel := by
    rw [← R.dual.injective.eq_iff (a := j) (b := R.unitLabel),R.dual_unit,eq_comm]
  by_cases hj : j = R.unitLabel
  · simp [projector,hj,R.dim_unit,R.dual_unit]
  simp [projector,hj,hd]

/-- Values of the combined diagram on simultaneous simple summands. The coefficient may
contain arbitrary multiplicity-space traces. -/
def evaluate (F : (Fin b → Fin n) → K) (u : Fin b → Fin n → K) : K :=
  ∑ j, F j * ∏ t, u t (j t)

def weight (c : Fin b → Fin n) : ℤ := ∏ t, (R.dim (c t) : ℤ)

theorem weight_cast (c : Fin b → Fin n) :
    (R.weight c : K) = ∏ t, (R.dim (c t) : K) := by
  simp [weight]

/-- Simultaneous expansion of the projectors gives a denominator independent of the
dimensions of the multiplicity spaces. -/
theorem evaluate_projectors (F : (Fin b → Fin n) → K) :
    (N : K)^(2*b) * evaluate F (fun _ => R.projector) =
    ∑ c : Fin b → Fin n, (R.weight c : K) * evaluate F (fun t => R.meridian (c t)) := by
  simp only [evaluate,Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin b → Fin n)))
    (t := (Finset.univ : Finset (Fin b → Fin n)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, pow_mul, show ((N : K)^2)^b =
    ∏ _t : Fin b, (N : K)^2 by simp, ← Finset.prod_mul_distrib]
  simp only [R.project]
  rw [Fintype.prod_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [R.weight_cast,Finset.prod_mul_distrib,mul_left_comm]

end ModularRow

variable {V E : Type*} [Fintype V] [Fintype E] {G : Wiring V E} {Allowed : K → Prop}

/-- The two geometric evaluations in the ribbon calculus. -/
def CableData (Allowed : K → Prop) (N : ℕ) (G : Wiring V E) (x : K) : Prop :=
  ∃ (n : ℕ) (R : ModularRow K N n) (F : (Fin (excess V E) → Fin n) → K),
    x = (N : K)^(2 * G.arityCount 2) *
      ModularRow.evaluate F (fun _ => R.projector) ∧
    ∀ c : Fin (excess V E) → Fin n,
      Allowed (ModularRow.evaluate F (fun t => R.meridian (c t)))

theorem CableData.expansion {x : K} (h : CableData Allowed N G x) :
    Expansion Allowed N G x := by
  obtain ⟨n,R,F,hx,hc⟩ := h
  let e := (Fintype.equivFin (Fin (excess V E) → Fin n)).symm
  refine ⟨_, R.weight ∘ e, fun i =>
    ModularRow.evaluate F (fun t => R.meridian (e i t)),fun i => hc (e i),?_⟩
  rw [hx,mul_left_comm,R.evaluate_projectors, ← e.sum_comp]
  rfl

variable {I : E → Type*} [DecidableEq E] [∀ e, Fintype (I e)]

structure Ribbons (Allowed : K → Prop) (N : ℕ) (G : Wiring V E)
    (A : Entries V I K) : Prop where
  local_entries : UsesPorts G A
  original : CableData Allowed N G (contract A)
  rewired : ∀ a n, (G.cycle a n).Connected → UsesPorts (G.cycle a n) (copies A a n) →
    CableData Allowed N (G.cycle a n) (contract (copies A a n))

theorem Ribbons.expands {A : Entries V I K} (h : Ribbons Allowed N G A) :
    Expands Allowed N G A :=
  ⟨h.local_entries, h.original.expansion,
   fun a n hc hu => (h.rewired a n hc hu).expansion⟩

open LeanK6.PeriodMaps LeanK6.GroundField LeanK6.TracePairing

variable {L : Type*} [Field L] (f : AlgebraicClosure ℚ →+* L)
    (p : ℕ) [Fact p.Prime]

/-- Closure of a single braid with an allowed framing factor. The input matrices are over
the algebraic closure of the rationals. The arithmetic lattices and the local values
refer to different embeddings. -/
def ClosedBraid (x : PadicAlgCl p) : Prop :=
  ∃ (n : ℕ) (s d m q : Fin n → ℕ)
    (B : ∀ i, Matrix (Fin (s i)) (Fin (s i)) (AlgebraicClosure ℚ))
    (θ : AlgebraicClosure ℚ) (r : ℕ), 0 < r ∧ θ ^ r = 1 ∧
    (∀ i, 0 < m i) ∧
    (∀ i, Nonempty (Padded (((B i).map f) ^ m i) (Fin (q i) → L))) ∧
    x = localEmbedding p θ * ∑ i, (d i : PadicAlgCl p) *
       Matrix.trace ((B i).map (localEmbedding p))

theorem closedBraid_integral (x : PadicAlgCl p) (h : ClosedBraid f p x) :
    AtLeast (finiteValue p) 0 x := by
  obtain ⟨n,s,d,m,q,B,θ,r,hr,hθ,hm,hP,rfl⟩ := h
  exact weighted_trace_nonnegative f p (localEmbedding p) B d
    (fun i => ⟨m i, hm i, integral_spectrum_of_padded (hP i).some⟩) hr hθ

/-- Integer combinations allow for self-duality signs and decomposition
of nonsimple colors. The empty link contributes a separate integer. -/
def LinkValue (x : PadicAlgCl p) : Prop :=
  ∃ (n : ℕ) (a : ℤ) (z : Fin n → ℤ) (J : Fin n → PadicAlgCl p),
    (∀ i, ClosedBraid f p (J i)) ∧ x = (a : PadicAlgCl p) + ∑ i, (z i : PadicAlgCl p) * J i

theorem link_integral (x : PadicAlgCl p) (h : LinkValue f p x) :
    AtLeast (finiteValue p) 0 x := by
  obtain ⟨n,a,z,J,hJ,rfl⟩ := h
  have hv := finiteValue_normalized p
  have ha := finiteValue_nonarch p
  apply ha 0 _ _ (integral_int hv a)
  apply Finset.sum_induction _ (AtLeast (finiteValue p) 0) (ha 0) (Or.inl rfl)
  exact fun i _ => integral_product hv (integral_int hv _) (closedBraid_integral f p _ (hJ i))

/-- From padded lattices and the two diagram identifications to p-integrality
of a connected contraction. There is no semisimplicity hypothesis on the
cut endomorphism, and no good reduction hypothesis on the category. -/
theorem contraction_from_ribbons [Nonempty V] (hN : N ≠ 0)
    (hc : G.Connected) (hout : ∀ x, G.outputs x ≤ 2)
    (A : Entries V I (PadicAlgCl p)) (hx : Ribbons (LinkValue f p) N G A) :
    AtLeast (finiteValue p) 0 (contract A) :=
  connected_integral (finiteValue_normalized p) (finiteValue_nonarch p) hN
    (link_integral f p) hc hout A hx.expands


section Components

variable {C : Type*} [Fintype C] [DecidableEq C] {X Y : C → Type*}
    [∀ c, Fintype (X c)] [∀ c, Fintype (Y c)] [∀ c, DecidableEq (Y c)]
    {D : ∀ c, Y c → Type*} [∀ c e, Fintype (D c e)]

/-- Place component tensors side by side without changing edge labels. -/
def juxtapose (A : ∀ c, Entries (X c) (D c) K) :
    Entries (Σ c, X c) (fun e : Σ c, Y c => D e.1 e.2) K :=
  fun x j k => A x.1 x.2 (fun e => j ⟨x.1,e⟩) (fun e => k ⟨x.1,e⟩)

theorem juxtapose_contract (A : ∀ c, Entries (X c) (D c) K) :
    contract (juxtapose A) = ∏ c, contract (A c) := by
  unfold contract
  rw [← (Equiv.piCurry D).symm.sum_comp,Fintype.prod_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.prod_sigma]
  rfl

/-- Includes the empty graph and components whose edge assignment type
is empty. The input is given in connected-component indexing. -/
theorem complete_from_ribbons [∀ c, Nonempty (X c)] (hN : N ≠ 0)
    (G' : ∀ c, Wiring (X c) (Y c)) (h : ∀ c, (G' c).Connected)
    (hout : ∀ c x, (G' c).outputs x ≤ 2)
    (A : ∀ c, Entries (X c) (D c) (PadicAlgCl p))
    (hx : ∀ c, Ribbons (LinkValue f p) N (G' c) (A c)) :
    AtLeast (finiteValue p) 0 (contract (juxtapose A)) := by
  rw [juxtapose_contract]
  exact integral_many (finiteValue_normalized p) _
    (fun c => contraction_from_ribbons f p hN (h c) (hout c) (A c) (hx c))

end Components

end LeanK6.IntegralTensors
