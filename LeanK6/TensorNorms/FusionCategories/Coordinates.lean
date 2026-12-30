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
public import LeanK6.Divisibility.TraceEstimates.Coordinates
public import LeanK6.TensorNorms.FusionCategories.Subsequence
public import LeanK6.TensorNorms.FusionNorms.Stable
public import LeanK6.TensorNorms.FusionNorms.Uniform

@[expose] public section
noncomputable section
namespace LeanK6.Power.Half.Double.Fus

open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.Power.Half
open LeanK6.Flag.TensorSlots hiding Letter Slot

open scoped Kronecker TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500

variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Ring H] [HopfAlgebra (Local p) H]
  [Fintype ι] [DecidableEq ι] {t : Table ι}
  {b : Basis ι (Local p) H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}

local notation "K" => Local p

open LeanK6.Power LeanK6.Power.Half.Double.Fus.Central.Powering
open Filter Topology

variable {Sm : Type} {Λ : Labels Sm (Letter.{0} t (read b))}
    [Fintype Sm] [DecidableEq Sm] {𝓚 : Homs b hb Λ} {N : ℕ} (Q : Central 𝓚 N)
    {U V : Letter.{0} t (read b)}

/-- One basis of each fixed space Hom(F(j), F(i)), independent of the word. -/
abbrev SimpleBases (Λ : Labels Sm (Letter.{0} t (read b))) := ∀ i j : Sm, Basis (Fin (finrank (Local p)
  (arrows (Λ j).R (Λ i).R))) (Local p) (arrows (Λ j).R (Λ i).R)

def fixedBases : SimpleBases Λ := (Q.price_in_simple_bases).choose

/-- b(f) in the chosen bases. Empty coordinate families have infimum +∞. -/
def coordB (B : SimpleBases Λ) (u : Form b hb Λ U) (v : Form b hb Λ V) (f : arrows U.R V.R) :
    WithTop ℝ :=
  Finset.univ.inf fun i : Q.Cell v =>
    Finset.univ.inf fun j : Q.Cell u =>
      Finset.univ.inf fun k => ν p ((B i.1 j.1).repr (Q.homPart u v f i j) k)

/-- For this particular choice of fixed bases the coordinate minimum
also equals the minimum over entries of the rectangular blocks. -/
theorem coordB_price (u : Form b hb Λ U) (v : Form b hb Λ V) (f : arrows U.R V.R) :
    coordB Q (fixedBases Q) u v f = Q.price u v f.val := by
  apply eq_of_forall_le_iff
  intro a
  rw [(Q.price_in_simple_bases).choose_spec u v f a]
  simp only [coordB,fixedBases,Finset.le_inf_iff,Finset.mem_univ,forall_const]

/-- b of the ordered k-fold tensor power, with degree zero the identity. -/
def coordPower (u : Form b hb Λ U) (v : Form b hb Λ V) (f : arrows U.R V.R) (k : ℕ) :
    WithTop ℝ :=
  coordB Q (fixedBases Q) (label u k) (label v k)
    ⟨_,tower_mem (fun _ : Fin k => f)⟩

theorem power_price (u : Form b hb Λ U) (v : Form b hb Λ V) (f : arrows U.R V.R) (k : ℕ) :
    coordPower Q u v f k = (words Q u v).pure f k :=
  coordB_price Q (label u k) (label v k) ⟨_,tower_mem (fun _ : Fin k => f)⟩

/-- The norm s of §6.1 presented as a limit. The limit argument below
proves that untopD is only applied to finite values for nonzero f. -/
def coordCost (u : Form b hb Λ U) (v : Form b hb Λ V) (f : arrows U.R V.R) : WithTop ℝ := by
  classical
  exact if f = 0 then ⊤ else ↑(limUnder atTop
    (fun k : ℕ => (coordPower Q u v f k).untopD 0 / k) : ℝ)

variable {Q} (L : Q.Ledger) (hQ : Q.Ribbon hs)
include hQ

theorem stable_mixed (u : Form b hb Λ U) (v : Form b hb Λ V) :
    IsNorm (ν p) (L.cost u v) := by
  apply LeanK6.Divisibility.mixed_norm (L.coarse hQ u v)
  constructor
  · exact (L.structural (hQ.ident .unit)).widen (by linarith only [L.pos])
  · have h := Q.price_trace .unit (1 : Matrix Unit Unit (Local p))
    rw [show Matrix.trace (1 : Matrix Unit Unit (Local p)) = 1 by simp,(ν p).map_one] at h
    exact h.trans (le_add_of_nonneg_left (WithTop.coe_nonneg.mpr (by linarith only [L.pos])))

theorem coordinate_limit (u : Form b hb Λ U) (v : Form b hb Λ V) (f : arrows U.R V.R)
    (hf : f ≠ 0) :
    (∀ k, coordPower Q u v f k ≠ ⊤) ∧
    Tendsto (fun k : ℕ => (coordPower Q u v f k).untopD 0 / k) atTop
      (𝓝 ((words Q u v).rate (42*L.C) f)) := by
  simp_rw [power_price]
  exact ⟨((L.coarse hQ u v).paired f hf).1,(L.coarse hQ u v).limit hf⟩

theorem coordCost_eq (u : Form b hb Λ U) (v : Form b hb Λ V) :
    coordCost Q u v = L.cost u v := by
  ext f
  by_cases hf : f = 0
  · subst f
    simp [coordCost,Central.Ledger.cost,Words.stable_zero]
  rw [coordCost,ite_eq_right hf,(coordinate_limit L hQ u v f hf).2.limUnder_eq,
    Central.Ledger.cost,Words.stable_ne_zero _ hf]

open LeanK6.Power.Half.Double.Fus.Central (Fee)

/-- b ≤ s + 49C. The degree-one tensor has a trailing tensor unit,
so the first comparison carries the extra 7C. -/
theorem coordCost_lower (u : Form b hb Λ U) (v : Form b hb Λ V) (f : arrows U.R V.R) :
    Fee (49*L.C) (coordB Q (fixedBases Q) u v f) (coordCost Q u v f) := by
  rw [coordB_price,coordCost_eq L hQ]
  exact ((L.initial hQ u v f).trans (s := 42*L.C)
    ((L.coarse hQ u v).pure_one f).1).widen (by linarith only)

omit hQ in
/-- On ordered powers the trace identity has zero error in these bases. -/
theorem coordPower_trace (Q : Central 𝓚 N)
    (u : Form b hb Λ U) (v : Form b hb Λ V)
    (f : arrows U.R V.R) (g : arrows V.R U.R) (k : ℕ) :
    coordPower Q v u g k + coordPower Q u v f k ≤ ν p (Matrix.trace (g.val*f.val)^k) := by
  rw [power_price,power_price,← tower_trace (b:=b) (hb:=hb) f g k]
  exact (Q.price_comp (label u k) (label v k) (label u k)
    (tower b hb V U k (fun _ => g)) (tower b hb U V k (fun _ => f))).trans
    (Q.price_trace (label u k) _)

include L in
theorem coordCost_trace (u : Form b hb Λ U) (v : Form b hb Λ V)
    (f : arrows U.R V.R) (g : arrows V.R U.R) :
    coordCost Q v u g + coordCost Q u v f ≤ ν p (Matrix.trace (g.val*f.val)) := by
  rw [coordCost_eq L hQ,coordCost_eq L hQ]
  apply (L.coarse hQ v u).trace (L.coarse hQ u v) _ _ _ (D := 0)
  intro k
  rw [WithTop.coe_zero,zero_add,← power_price,← power_price]
  exact coordPower_trace Q u v f g k

variable (u : Form b hb Λ U) (v : Form b hb Λ V)
    (e : arrows V.R U.R ≃ₗ[Local p] Dual (Local p) (arrows U.R V.R))
    (he : ∀ f g, e f g = Matrix.trace (f.val * g.val))

include he in
/-- Infimum over opposite arrows. Together with coordCost_lower this
gives b − C₀ ≤ s ≤ s♯ ≤ b♯ + C₀ (here C₀ = 49C). -/
theorem coordCost_sharp (g : arrows V.R U.R) :
    coordCost Q v u g ≤ Orthogonal.dual (ν p) (coordCost Q u v) (e g) ∧
    Fee (49*L.C) (Orthogonal.dual (ν p) (coordCost Q u v) (e g))
      (Orthogonal.dual (ν p) (coordB Q (fixedBases Q) u v) (e g)) := by
  have h : IsNorm (ν p) (coordCost Q u v) := by
    rw [coordCost_eq L hQ]
    exact stable_mixed L hQ u v
  constructor
  · apply (h.dual_iff (local_balls p) (ν_surjective p) _ _).mpr
    intro f
    rw [he]
    exact coordCost_trace L hQ u v f g
  · have hb : IsNorm (ν p) (coordB Q (fixedBases Q) u v) := by
      rw [show coordB Q (fixedBases Q) u v = Q.under u v from
        funext (coordB_price Q u v)]
      exact Q.under_norm u v
    exact dual_compare _ _ hb h (local_balls p) (ν_surjective p) (49*L.C)
      (coordCost_lower L hQ u v) (e g)

include he in
/-- The upper bound follows from s♯ ≤ b♯ + 49C, b♯ ≤ b + C,
and one more use of b ≤ s + 49C. -/
theorem coordCost_gap :
    PairingGap (ν p) (coordCost Q u v) (coordCost Q v u) e
      ((99*L.C : ℝ) : WithTop ℝ) where
  lower g := (coordCost_sharp L hQ u v e he g).1
  upper g := by
    have h : Fee L.C (Orthogonal.dual (ν p) (coordB Q (fixedBases Q) u v) (e g))
        (coordB Q (fixedBases Q) v u g) := by
      rw [show coordB Q (fixedBases Q) u v = Q.under u v from
        funext (coordB_price Q u v),coordB_price]
      exact L.dual_upper v u e he g
    exact (((coordCost_sharp L hQ u v e he g).2.trans h).trans
      (coordCost_lower L hQ v u g)).widen (s := 99*L.C) (by linarith only)

theorem array_blocks (f : arrows U.R V.R) (k n : ℕ) :
    Central.Wave.Same Q (array hs (label u k) (label v k)
      (fun _ : Fin n => ⟨_,tower_mem (fun _ : Fin k => f)⟩))
      (array hs u v (fun _ : Fin (k*n) => f)) := by
  let y : arrows (obj b hb U k).R (obj b hb V k).R :=
    ⟨_,tower_mem (fun _ : Fin k => f)⟩
  induction n with
  | zero =>
    rw [mul_zero]
    exact Central.Wave.Same.refl hQ _
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm (k*n) k]
    refine (array_cons hQ (label u k) (label v k) (fun _ : Fin (n+1) => y)).symm.trans ?_
    refine ((Central.Wave.Same.refl hQ _).join ih).trans ?_
    have h := array_append hQ u v (fun _ : Fin k => f) (fun _ : Fin (k*n) => f)
    rw [append_const] at h
    exact h

include L in
/-- s(f^⊗k) = k s(f) by the subsequence of powers of degree k n. -/
theorem coordCost_power (f : arrows U.R V.R) (k : ℕ) :
    coordCost Q (label u k) (label v k) ⟨_,tower_mem (fun _ : Fin k => f)⟩ =
      k • coordCost Q u v f := by
  simp only [coordCost_eq L hQ]
  by_cases hk : k = 0
  · subst k
    rw [zero_smul]
    exact L.cost_unit hQ
  let y : arrows (obj b hb U k).R (obj b hb V k).R :=
    ⟨_,tower_mem (fun _ : Fin k => f)⟩
  apply (L.coarse hQ u v).stable_subsequence (L.coarse hQ (label u k) (label v k))
    f y (Nat.pos_of_ne_zero hk) (22*L.C)
  · intro n
    exact (L.folded hQ (label (label u k) n) (label (label v k) n)
      (label u (k*n)) (label v (k*n)) (array_blocks hQ u v f k n).forth).le
  intro n
  exact (L.folded hQ (label u (k*n)) (label v (k*n))
    (label (label u k) n) (label (label v k) n) (array_blocks hQ u v f k n).back).le

include L in
/-- The estimate b(Fa) ≥ r(a) − 2C on ordered powers implies the
exact inequality s(Fa) ≥ r(a) after division by their length. -/
theorem coordCost_central (f : 𝓚.hom u v) :
    Q.r u v f ≤ coordCost Q u v ⟨f.val,𝓚.arr f.property⟩ := by
  apply LeanK6.Divisibility.cancel_power_error (c := 2*L.C + 49*L.C)
  intro k
  let a : arrows U.R V.R := ⟨f.val,𝓚.arr f.property⟩
  have r : Fee (2*L.C) (k • Q.r u v f) (coordPower Q u v a k) := by
    rw [power_price]
    exact L.incoming hQ u v f k
  rw [← coordCost_power L hQ u v _ k]
  exact r.trans (coordCost_lower L hQ (label u k) (label v k)
    ⟨_,tower_mem (fun _ : Fin k => a)⟩)

end LeanK6.Power.Half.Double.Fus
