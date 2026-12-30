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

public import LeanK6.InvariantTensors.Contractions.Assemble

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Scalar balance for the mixed action

Act by the integral gauge (p+1)I in a single color. A nonzero restriction must have as
many output as input ports of that color. This gives port numberings independently of
Schur–Weyl duality.
-/
noncomputable section
namespace LeanK6.IntegralTensors.Orbit
open LeanK6.GroundField LeanK6.TracePairing Permutation
variable {I J : Type*} (d : I → ℕ) (s t : J → List I)
  (p : ℕ) [hp : Fact p.Prime] {r : ℕ} (j : Fin r → J)

def qp : PadicAlgCl p := ((p+1 : ℕ) : PadicAlgCl p)

theorem qp_ne : qp p ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)

theorem qp_val : finiteValue p (qp p) = 0 := by
  have h : ¬ p ∣ p+1 := fun hd =>
    hp.out.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp hd)
  rw [qp,(finiteValue_normalized p).nat _ (Nat.succ_ne_zero _),
    Nat.factorization_eq_zero_of_not_dvd h,Nat.cast_zero]

theorem qp_inv : finiteValue p ((qp p)⁻¹) = 0 := by
  have hv := finiteValue_normalized p
  have he := hv.mul _ _ (qp_ne p) (inv_ne_zero (qp_ne p))
  have h1 : finiteValue p 1 = 0 := by simpa using hv.nat 1 one_ne_zero
  rwa [mul_inv_cancel₀ (qp_ne p),h1,qp_val,zero_add,eq_comm] at he

variable [DecidableEq I]

def unitAt (c i : I) (b : Bool) : PadicAlgCl p :=
  if i = c then if b then qp p else (qp p)⁻¹ else 1

def scalarEntries (c : I) (z : GaugeIndex d) :=
  unitAt p c z.1 z.2.1 * (1 : Matrix (Fin (d z.1)) (Fin (d z.1)) (PadicAlgCl p))
    z.2.2.1 z.2.2.2

def scalarGauge (c : I) : IntegralGauge p d := by
  refine ⟨scalarEntries d p c,?_,?_⟩
  · intro i b
    change (unitAt p c i b • (1 : Matrix (Fin (d i)) (Fin (d i)) (PadicAlgCl p))) *
      (unitAt p c i (!b) • (1 : Matrix (Fin (d i)) (Fin (d i)) (PadicAlgCl p))) = 1
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.one_mul]
    by_cases h : i = c <;> cases b <;> simp [unitAt,h,qp_ne]
  · rintro ⟨i,b,u,v⟩
    rw [local_iff]
    have h1 : finiteValue p 1 = 0 := by
      simpa using (finiteValue_normalized p).nat 1 one_ne_zero
    by_cases h : i = c <;> by_cases h' : u = v <;> cases b <;>
      simp [scalarEntries,unitAt,Matrix.one_apply,h,h',AtLeast,qp_val,qp_inv,h1]

theorem scalar_word (c : I) (w : List I) (b : Bool)
    (u v : WordIndex d w) :
    (∏ l, matrixAt d (scalarGauge d p c).val (w.get l) b (u l) (v l)) =
    (∏ l, unitAt p c (w.get l) b) * if u = v then 1 else 0 := by
  classical
  simp only [matrixAt,Matrix.of_apply,scalarGauge,scalarEntries,Matrix.one_apply,
    Finset.prod_mul_distrib,Finset.prod_boole,Finset.mem_univ,forall_true_left]
  simp only [← funext_iff]

theorem scalar_off (c : I) (z : J) (u v : PairIndex d s t z) (h : u ≠ v) :
    block d s t (scalarGauge d p c) z u v = 0 := by
  rw [block,scalar_word,scalar_word]
  by_cases hu : u.1 = v.1
  · have hv : v.2 ≠ u.2 := fun h' => h (Prod.ext hu h'.symm)
    rw [ite_eq_right hv,mul_zero,mul_zero]
  rw [ite_eq_right hu,mul_zero,zero_mul]

abbrev portCount (c : I) := Fintype.card {x : Port s j // label s j x = c}

theorem scalar_prod (c : I) (b : Bool) :
    (∏ i, ∏ l, unitAt p c ((s (j i)).get l) b) =
      (if b then qp p else (qp p)⁻¹) ^ portCount s j c := by
  have hh := (Fintype.prod_sigma (fun x : Port s j => unitAt p c (label s j x) b)).symm
  rw [← show (∏ x : Port s j, unitAt p c (label s j x) b) =
    ∏ i, ∏ l, unitAt p c ((s (j i)).get l) b from hh.symm]
  unfold unitAt
  rw [Finset.prod_ite]
  simp only [Finset.prod_const,one_pow,mul_one,
    portCount,Fintype.card_subtype]

theorem scalar_diagonal (c : I) (u : Slice d s t j) :
    (∏ i, block d s t (scalarGauge d p c) (j i) (u i) (u i)) =
      qp p ^ portCount t j c * (qp p ^ portCount s j c)⁻¹ := by
  simp only [block,scalar_word,ite_true,mul_one,Finset.prod_mul_distrib,
    scalar_prod,inv_pow,ite_false,Bool.false_eq_true]

theorem balanced {T : Slice d s t j → PadicAlgCl p}
    (h : Invariant d s t j T) (hne : T ≠ 0) (c : I) :
    portCount t j c = portCount s j c := by
  classical
  obtain ⟨u,hu⟩ : ∃ u, T u ≠ 0 := Function.ne_iff.mp hne
  have hs := h (scalarGauge d p c) u
  rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)] at hs
  · rw [scalar_diagonal] at hs
    have he := mul_left_cancel₀ hu (hs.trans (mul_one _).symm)
    rw [← div_eq_mul_inv,div_eq_one_iff_eq (pow_ne_zero _ (qp_ne p))] at he
    apply Nat.pow_right_injective (a := p+1) (by have := hp.out.two_le; omega)
    exact_mod_cast (show (((p+1 : ℕ) : PadicAlgCl p) ^ portCount t j c) =
      ((p+1 : ℕ) : PadicAlgCl p)^portCount s j c from he)
  · intro v _ hv
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (scalar_off d s t p c (j i) _ _ hi),mul_zero]


def numbering {m : ℕ} (e : Fin m ≃ I) (a : Fin m → ℕ)
    (h : ∀ i, a i = portCount s j (e i)) :
    (Σ i, Fin (a i)) ≃ Port s j :=
  (Equiv.sigmaCongr (β₂ := fun c => {x : Port s j // label s j x = c})
    e (fun i => (finCongr (h i)).trans (Fintype.equivFin _).symm)).trans
      (Equiv.sigmaFiberEquiv (label s j))

theorem numbering_label {m : ℕ} (e : Fin m ≃ I) (a : Fin m → ℕ)
    (h : ∀ i, a i = portCount s j (e i)) (z : Σ i, Fin (a i)) :
    label s j (numbering s j e a h z) = e z.1 :=
  ((Fintype.equivFin {x : Port s j // label s j x = e z.1}).symm
    (finCongr (h z.1) z.2)).property

variable [Finite I]
theorem first_placement {T : Slice d s t j → PadicAlgCl p}
    (h : Invariant d s t j T) (hne : T ≠ 0) :
    ∃ F : Frame 0, Nonempty (Placement d s t j F) := by
  letI := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  let a := fun i => portCount t j (e i)
  have h' : ∀ i, a i = portCount s j (e i) := fun i => balanced d s t p j h hne (e i)
  let F : Frame 0 :=
    ⟨Fintype.card I,a,d ∘ e,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  exact ⟨F,⟨e,fun _ => rfl,numbering t j e a (fun _ => rfl),numbering s j e a h',
    numbering_label t j e a (fun _ => rfl),numbering_label s j e a h'⟩⟩

end LeanK6.IntegralTensors.Orbit

open LeanK6.IntegralTensors
