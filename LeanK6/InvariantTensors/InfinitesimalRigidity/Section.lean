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

public import LeanK6.InvariantTensors.InfinitesimalRigidity.Scale
public import LeanK6.InvariantTensors.InfinitesimalRigidity.Coordinates

/-! # Finite slices for the simple-scalar action -/
@[expose] public section
noncomputable section
namespace LeanK6.Rigidity.Rules
open LeanK6.IntegralTensors.Orbit

variable {S k A : Type*} [Fintype S] [Field k] [CommRing A] [Algebra k A] (F : Rules S)

def diff (z : S → k) (l : Label S) := z l.1 + z l.2.1 - z l.2.2

/-- Infinitesimal scalar changes act on a matrix and its inverse with
opposite signs. -/
def ScalarDirection (φ : A →ₐ[k] k) (D : A →ₗ[k] k) (g : GaugeIndex F.n → A)
    (z : S → k) : Prop :=
  ∀ l b i j, D (g ⟨l,b,i,j⟩) =
    (if b then diff z l else -diff z l) * φ (g ⟨l,b,i,j⟩)

theorem diff_test {φ : A →ₐ[k] k} {D : A →ₗ[k] k} (hd : DerivationRules φ D)
    (g : GaugeIndex F.n → A) (z : S → k) (hz : F.ScalarDirection φ D g z)
    (p : F.Chart) (a : S) :
    D (F.test p g a) = ((F.degree a : k) * z a) * φ (F.test p g a) := by
  have entry_pow (b c : S) :
      D (F.entry p g (a,b,c) ^ F.w a b c) =
        (F.w a b c • diff z (a,b,c)) * φ (F.entry p g (a,b,c) ^ F.w a b c) := by
    by_cases hn : 0 < F.n (a,b,c)
    · rw [nsmul_eq_mul]
      apply hd.pow
      unfold entry
      rw [dif_pos hn]
      exact hz _ true _ _
    · rw [show F.w a b c = 0 by simp [w,Nat.eq_zero_of_not_pos hn],
        pow_zero,hd.one,zero_smul,zero_mul]
  have he (b : S) := hd.prod Finset.univ
    (fun c => F.entry p g (a,b,c) ^ F.w a b c)
    (fun c => F.w a b c • diff z (a,b,c)) (entry_pow b)
  have h := hd.prod Finset.univ (fun b => ∏ c, F.entry p g (a,b,c) ^ F.w a b c)
    (fun b => ∑ c, F.w a b c • diff z (a,b,c)) he
  have hs : (∑ b, ∑ c, F.w a b c • diff z (a,b,c)) = (F.degree a : k) * z a := by
    rw [← nsmul_eq_mul]
    exact F.weighted_add z a
  rw [hs] at h
  exact h

theorem normalized_zero [CharZero k]
    {φ : A →ₐ[k] k} {D : A →ₗ[k] k} (hd : DerivationRules φ D)
    (g : GaugeIndex F.n → A) (z : S → k) (hz : F.ScalarDirection φ D g z)
    (p : F.Chart) (hp : ∀ a, F.test p g a = 1) : ∀ i, D (g i) = 0 := by
  have h0 (a : S) : z a = 0 := by
    have h := F.diff_test hd g z hz p a
    rw [hp a,hd.one,map_one φ,mul_one] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (Nat.cast_ne_zero.mpr (F.degree_pos a).ne')
  rintro ⟨l,b,i,j⟩
  rw [hz]
  simp [diff,h0]

theorem map_test (φ : A →ₐ[k] k) (p : F.Chart) (g : GaugeIndex F.n → A) (a : S) :
    φ (F.test p g a) = F.test p (φ ∘ g) a := by
  unfold test
  simp only [map_prod,map_pow]
  have he (l : Label S) : φ (F.entry p g l) = F.entry p (φ ∘ g) l := by
    unfold entry
    split
    · rfl
    · exact map_one φ
  simp only [he]

end LeanK6.Rigidity.Rules
