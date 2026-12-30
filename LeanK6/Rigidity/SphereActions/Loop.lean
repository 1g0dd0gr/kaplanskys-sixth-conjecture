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

public import LeanK6.Rigidity.SphereActions.Cluster

@[expose] public section

set_option autoImplicit false

/-! §4.1. The loop about a boundary divisor of the moduli of stable spheres:
the marks of a small cluster turn while the other marks follow the position
of the cluster. It reads as the full turn of the disk about the cluster. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Filter Set
open LeanK6.ColoredSpheres.Braid.DiskBraids
open LeanK6.PeriodMaps.Sphere.Geo
open scoped Classical

namespace Step
variable {B G S : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace S] {τ : Step B G}

/-- Along a constant map the flat functions are constant. -/
theorem Flat.still [PreconnectedSpace S] {H : S → B} {f : S → G} (hf : τ.Flat H f) {b : B}
    (hH : ∀ s, H s = b) (s t : S) : f s = f t := by
  have one : τ.Flat H (fun _ => (1 : G)) := fun s => Eventually.of_forall fun t => by
    rw [hH,hH,τ.self,mul_one]
  have h := hf.transport one s t
  rw [inv_one,mul_one,inv_mul_eq_one] at h
  exact h

/-- Homotopic paths have the same transport. -/
theorem Flat.ends {H : ℝ × ℝ → B} (hH : Continuous H) {p : ℝ} {x₀ x₁ : B}
    (h₀ : ∀ u, H (u,0) = x₀) (h₁ : ∀ u, H (u,p) = x₁) {f g : ℝ → G}
    (hf : τ.Flat (fun θ => H (0,θ)) f) (hg : τ.Flat (fun θ => H (1,θ)) g) :
    (f 0)⁻¹ * f p = (g 0)⁻¹ * g p := by
  obtain ⟨F,hF,-⟩ := exists_flat (τ := τ) hH (0,0) 1
  have a₀ := (hF.comp (k := fun θ : ℝ => ((0 : ℝ),θ)) (by fun_prop)).transport hf 0 p
  have a₁ := (hF.comp (k := fun θ : ℝ => ((1 : ℝ),θ)) (by fun_prop)).transport hg 0 p
  have b₀ := (hF.comp (k := fun u : ℝ => (u,(0 : ℝ))) (by fun_prop)).still h₀ 0 1
  have b₁ := (hF.comp (k := fun u : ℝ => (u,p)) (by fun_prop)).still h₁ 0 1
  rw [← a₀,← a₁]
  exact congrArg₂ (fun x y => x⁻¹ * y) b₀ b₁

end Step

variable {m : ℕ}

/-- Small vectors M at the positions L, which coincide exactly for the marks
of the cluster I. -/
structure Bunch (L M : Fin m → ℂ) (I : Set (Fin m)) (c : ℂ) : Prop where
  center : ∀ i ∈ I, L i = c
  inside : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → M i ≠ M j
  outside : ∀ i j, i ≠ j → ¬ (i ∈ I ∧ j ∈ I) → ‖M i‖ + ‖M j‖ < ‖L i - L j‖

namespace Bunch
variable {L M : Fin m → ℂ} {I : Set (Fin m)} {c : ℂ} (h : Bunch L M I c)
include h

theorem injective (θ : ℝ) {N : Fin m → ℂ} (hI : ∀ i ∈ I, N i = spinBy θ (M i))
    (hN : ∀ i, ‖N i‖ ≤ ‖M i‖) : Function.Injective fun i => L i + N i := by
  intro i j e
  by_contra ne
  dsimp only at e
  by_cases b : i ∈ I ∧ j ∈ I
  · rw [h.center i b.1,h.center j b.2,hI i b.1,hI j b.2] at e
    exact h.inside i b.1 j b.2 ne (spinBy_injective θ (add_left_cancel e))
  · have k := h.outside i j ne b
    have d : L i - L j = N j - N i := by linear_combination e
    rw [d] at k
    linarith [norm_sub_le (N j) (N i),hN i,hN j]

/-- All small vectors turn. -/
def orbit (θ : ℝ) : Conf m := ⟨fun i => L i + spinBy θ (M i),
  h.injective θ (fun _ _ => rfl) fun _ => (norm_spinBy _ _).le⟩

theorem orbit_val (θ : ℝ) (i : Fin m) : (h.orbit θ).val i = L i + spinBy θ (M i) := rfl

theorem orbit_period (θ : ℝ) : h.orbit (θ + 2*Real.pi) = h.orbit θ := by
  apply Subtype.ext
  funext i
  change L i + spinBy (θ + 2*Real.pi) (M i) = L i + spinBy θ (M i)
  rw [two_mul,spinBy_add,spinBy_add,spinBy_pi,spinBy_pi,neg_neg]

theorem isolated : Isolated (h.orbit 0) c I := by
  intro i hi j hj
  have ne : i ≠ j := fun e => hj (e ▸ hi)
  have k := h.outside i j ne fun q => hj q.2
  rw [orbit_val,orbit_val,spinBy_zero,spinBy_zero,← h.center i hi,add_sub_cancel_left]
  have e : L i - L j = M j - (L j + M j - L i) := by ring
  rw [e] at k
  linarith [norm_sub_le (M j) (L j + M j - L i)]

theorem spin_transport {f g : ℝ → Disk m} (hf : (crossing m).Flat h.orbit f)
    (hg : (crossing m).Flat (spin (h.orbit 0) h.isolated) g) :
    (f 0)⁻¹ * f (2*Real.pi) = (g 0)⁻¹ * g (2*Real.pi) := by
  let N (p : ℝ × ℝ) (i : Fin m) : ℂ := if i ∈ I then spinBy p.2 (M i) else
    ((1 - clamp p.1 : ℝ) : ℂ) * spinBy p.2 (M i) + ((clamp p.1 : ℝ) : ℂ) * M i
  have hN (p : ℝ × ℝ) (i : Fin m) : ‖N p i‖ ≤ ‖M i‖ := by
    change ‖if i ∈ I then _ else _‖ ≤ _
    split_ifs
    · exact (norm_spinBy _ _).le
    · have a := clamp_nonneg p.1
      have b := clamp_le p.1
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,norm_spinBy,
        Real.norm_of_nonneg a,Real.norm_of_nonneg (by linarith)]
      linarith
  let H (p : ℝ × ℝ) : Conf m := ⟨fun i => L i + N p i,
    h.injective p.2 (fun i hi => ite_eq_left hi) (hN p)⟩
  have hH : Continuous H := by
    refine Continuous.subtype_mk (continuous_pi fun i => continuous_const.add ?_) _
    have c₁ : Continuous fun p : ℝ × ℝ => clamp p.1 := clamp_continuous.comp continuous_fst
    have c₂ : Continuous fun p : ℝ × ℝ => spinBy p.2 (M i) :=
      (spinBy_continuous _).comp continuous_snd
    by_cases hi : i ∈ I
    · simp only [N,ite_eq_left hi]
      exact c₂
    · simp only [N,ite_eq_right hi]
      fun_prop
  have start (u : ℝ) : H (u,0) = h.orbit 0 := by
    apply Subtype.ext
    funext i
    change L i + N (u,0) i = L i + spinBy 0 (M i)
    congr 1
    change (if i ∈ I then _ else _) = _
    split_ifs
    · rfl
    · rw [spinBy_zero]
      push_cast
      ring
  have stop (u : ℝ) : H (u,2*Real.pi) = h.orbit 0 := by
    apply Subtype.ext
    funext i
    change L i + N (u,2*Real.pi) i = L i + spinBy 0 (M i)
    congr 1
    change (if i ∈ I then _ else _) = _
    rw [two_mul,spinBy_add,spinBy_pi,spinBy_pi,neg_neg,spinBy_zero]
    split_ifs
    · rfl
    · push_cast
      ring
  have e₀ : (fun θ => H (0,θ)) = h.orbit := by
    funext θ
    apply Subtype.ext
    funext i
    change L i + N (0,θ) i = L i + spinBy θ (M i)
    congr 1
    change (if i ∈ I then _ else _) = _
    split_ifs
    · rfl
    · rw [clamp_zero]
      push_cast
      ring
  have e₁ : (fun θ => H (1,θ)) = spin (h.orbit 0) h.isolated := by
    funext θ
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ I
    · rw [spin_in _ _ hi,orbit_val,h.center i hi,spinBy_zero,add_sub_cancel_left]
      change L i + N (1,θ) i = _
      rw [h.center i hi,show N (1,θ) i = _ from ite_eq_left hi]
    · rw [spin_out _ _ hi,orbit_val,spinBy_zero]
      change L i + N (1,θ) i = _
      rw [show N (1,θ) i = _ from ite_eq_right hi,clamp_one]
      push_cast
      ring
  rw [← e₀] at hf
  rw [← e₁] at hg
  exact Step.Flat.ends hH start stop hf hg

theorem orbit_continuous : Continuous h.orbit :=
  Continuous.subtype_mk (continuous_pi fun _ => continuous_const.add (spinBy_continuous _)) _

/-- The loop reads as a conjugate of a full twist. -/
theorem turn {f : ℝ → Disk m} (hf : (crossing m).Flat h.orbit f) :
    ∃ (b : Disk m) (l t : ℕ), l+t ≤ m ∧ (f 0)⁻¹ * f (2*Real.pi) = b * twist m l t * b⁻¹ := by
  obtain ⟨g,hg,-⟩ := Step.exists_flat (τ := crossing m) (spin_continuous h.isolated) 0 1
  rw [h.spin_transport hf hg]
  exact isolated_turn h.isolated hg

/-- The loop about a cluster in a strip is the full twist. -/
theorem strip_turn {f : ℝ → Disk m} (hf : (crossing m).Flat h.orbit f) {l t : ℕ}
    (s : Strip (h.orbit 0) c I l t) : (f 0)⁻¹ * f (2*Real.pi) = twist m l t := by
  obtain ⟨g,hg,-⟩ := Step.exists_flat (τ := crossing m) (spin_continuous h.isolated) 0 1
  rw [h.spin_transport hf hg]
  exact s.full_turn hg

/-- The transport over n turns. -/
theorem turns {f : ℝ → Disk m} {n : ℕ} (hn : n ≠ 0)
    (hf : (crossing m).Flat (fun θ => h.orbit (n*θ)) f) :
    ∃ g : ℝ → Disk m, (crossing m).Flat h.orbit g ∧
      (f 0)⁻¹ * f (2*Real.pi) = ((g 0)⁻¹ * g (2*Real.pi)) ^ n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hg := hf.comp (k := fun θ : ℝ => θ/n) (by fun_prop)
  have e : (fun θ : ℝ => h.orbit (n*θ)) ∘ (fun θ : ℝ => θ/n) = h.orbit := by
    funext θ
    change h.orbit (n*(θ/n)) = _
    rw [mul_div_cancel₀ _ hn']
  rw [e] at hg
  refine ⟨_,hg,?_⟩
  rw [← hg.period h.orbit_period n]
  change _ = (f (0/n))⁻¹ * f (n*(2*Real.pi)/n)
  rw [zero_div,mul_div_cancel_left₀ _ hn']

end Bunch
end LeanK6.PeriodMaps.Spheres
end
