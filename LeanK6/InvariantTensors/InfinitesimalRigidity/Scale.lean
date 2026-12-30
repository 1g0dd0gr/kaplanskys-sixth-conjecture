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

public import LeanK6.InvariantTensors.Contractions.GaugeProduct
public import LeanK6.InvariantTensors.InfinitesimalRigidity.Rules
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Representatives for trivalent bases modulo simple scalars -/
@[expose] public section
noncomputable section
namespace LeanK6.Rigidity.Rules
open LeanK6.IntegralTensors.Orbit

variable {S k R : Type*} [Fintype S] [Field k] [CommRing R] (F : Rules S)

def ratio (z : S → kˣ) (l : Label S) : kˣ := z l.1 * z l.2.1 / z l.2.2

def scalar (z : S → kˣ) (x : GaugeIndex F.n) : k :=
  let r := ratio z x.1
  (if x.2.1 then (r : k) else (↑(r⁻¹) : k)) *
    (1 : Matrix (Fin (F.n x.1)) (Fin (F.n x.1)) k) x.2.2.1 x.2.2.2

theorem scalar_ok (z : S → kˣ) : IsGauge F.n (F.scalar z) := by
  intro l b
  let r := ratio z l
  cases b
  · change ((↑(r⁻¹) : k) • (1 : Matrix (Fin (F.n l)) (Fin (F.n l)) k)) * ((r : k) • (1 : Matrix (Fin (F.n l)) (Fin (F.n l)) k)) = 1
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,Units.inv_mul,one_smul]
  · change ((r : k) • (1 : Matrix (Fin (F.n l)) (Fin (F.n l)) k)) * ((↑(r⁻¹) : k) • (1 : Matrix (Fin (F.n l)) (Fin (F.n l)) k)) = 1
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,Units.mul_inv,one_smul]

def scale (z : S → kˣ) (g : GaugeIndex F.n → k) :=
  compose F.n g (F.scalar z)

theorem scale_forward (z : S → kˣ) (g : GaugeIndex F.n → k) (l : Label S)
    (i j : Fin (F.n l)) :
    F.scale z g ⟨l,true,i,j⟩ = ↑(ratio z l) * g ⟨l,true,i,j⟩ := by
  change (matrixAt F.n g l true * ((ratio z l : k) • (1 : Matrix (Fin (F.n l)) (Fin (F.n l)) k))) i j = _
  rw [Matrix.mul_smul,Matrix.mul_one]
  rfl

theorem scale_backward (z : S → kˣ) (g : GaugeIndex F.n → k) (l : Label S)
    (i j : Fin (F.n l)) :
    F.scale z g ⟨l,false,i,j⟩ = (↑((ratio z l)⁻¹) : k) * g ⟨l,false,i,j⟩ := by
  change (((↑((ratio z l)⁻¹) : k) • (1 : Matrix (Fin (F.n l)) (Fin (F.n l)) k)) *
    matrixAt F.n g l false) i j = _
  rw [Matrix.smul_mul,Matrix.one_mul]
  rfl

theorem scale_inv (z : S → kˣ) (g : GaugeIndex F.n → k) :
    F.scale z⁻¹ (F.scale z g) = g := by
  have he (l : Label S) : ratio z⁻¹ l = (ratio z l)⁻¹ := by
    simp only [ratio,Pi.inv_apply,div_eq_mul_inv,mul_inv]
  funext ⟨l,b,i,j⟩
  cases b
  · rw [scale_backward,scale_backward,he,inv_inv,← mul_assoc,Units.mul_inv,one_mul]
  · rw [scale_forward,scale_forward,he,← mul_assoc,Units.inv_mul,one_mul]

/-- Select one entry from every nonempty matrix. -/
abbrev Chart := ∀ l : Label S, 0 < F.n l → Fin (F.n l) × Fin (F.n l)

def entry (p : F.Chart) (g : GaugeIndex F.n → R) (l : Label S) : R :=
  if h : 0 < F.n l then g ⟨l,true,p l h⟩ else 1

def test (p : F.Chart) (g : GaugeIndex F.n → R) (a : S) : R :=
  ∏ b, ∏ c, F.entry p g (a,b,c) ^ (F.w a b c)

theorem chart_of_gauge (g : GaugeIndex F.n → k) (hg : IsGauge F.n g) :
    ∃ p : F.Chart, ∀ a, F.test p g a ≠ 0 := by
  have hex (l : Label S) (h : 0 < F.n l) :
      ∃ ij : Fin (F.n l) × Fin (F.n l), g ⟨l,true,ij⟩ ≠ 0 := by
    by_contra! hn
    have hz : matrixAt F.n g l true = 0 := Matrix.ext fun i j => hn (i,j)
    have he := hg l true
    rw [hz,Matrix.zero_mul] at he
    have := congrArg (fun M => M ⟨0,h⟩ ⟨0,h⟩) he
    simp at this
  choose p hp using hex
  refine ⟨p,fun a => Finset.prod_ne_zero_iff.mpr fun b _ =>
    Finset.prod_ne_zero_iff.mpr fun c _ => pow_ne_zero _ ?_⟩
  unfold entry
  split
  · exact hp _ _
  · exact one_ne_zero

theorem test_scale (z : S → kˣ) (g : GaugeIndex F.n → k) (p : F.Chart) (a : S) :
    F.test p (F.scale z g) a = (z a : k) ^ (F.degree a) * F.test p g a := by
  have hpow (b c : S) :
      F.entry p (F.scale z g) (a,b,c) ^ F.w a b c =
        (↑(ratio z (a,b,c)) : k) ^ F.w a b c * F.entry p g (a,b,c) ^ F.w a b c := by
    unfold entry
    split
    · rw [scale_forward,mul_pow]
    · simp [w, Nat.eq_zero_of_not_pos (by assumption : ¬ 0 < F.n (a,b,c))]
  unfold test
  simp only [hpow,Finset.prod_mul_distrib]
  congr 1
  have he := congrArg (Units.coeHom k) (F.weighted_mul z a)
  simp only [map_prod,map_pow] at he
  exact he

theorem normalize [IsAlgClosed k] (g : GaugeIndex F.n → k) (hg : IsGauge F.n g) :
    ∃ (p : F.Chart) (z : S → kˣ), ∀ a, F.test p (F.scale z g) a = 1 := by
  obtain ⟨p,hp⟩ := F.chart_of_gauge g hg
  have hex (a : S) : ∃ z : kˣ, (z : k) ^ F.degree a = (F.test p g a)⁻¹ := by
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (F.test p g a)⁻¹ (F.degree_pos a)
    have h : r ≠ 0 := fun e => inv_ne_zero (hp a)
      (hr.symm.trans (by rw [e,zero_pow (F.degree_pos a).ne']))
    exact ⟨Units.mk0 r h,hr⟩
  choose z hz using hex
  exact ⟨p,z,fun a => by rw [test_scale,hz,inv_mul_cancel₀ (hp a)]⟩

end LeanK6.Rigidity.Rules
