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
public import LeanK6.SphereIntegrality.NormDeformations.Intrinsic

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open Finset LeanK6.PeriodMaps.Harmonic.Elliptic
attribute [local instance] InnerProductSpace.complexToReal
variable {ι κ V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def avg (m : ι → ℕ) (s : Finset ι) : (ι → V) →ₗ[ℝ] V where
  toFun f := (∑ i ∈ s, (m i:ℝ))⁻¹ • ∑ i ∈ s, (m i:ℝ) • f i
  map_add' a b := by simp only [Pi.add_apply,smul_add,sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_apply,RingHom.id_apply]
    rw [smul_comm c]
    congr 1
    rw [Finset.smul_sum]
    exact sum_congr rfl fun i _ => smul_comm (m i:ℝ) c (a i)

namespace avg
variable {m : ι → ℕ} {s : Finset ι} {a b : ι → V}

theorem apply (m : ι → ℕ) (s : Finset ι) (a : ι → V) :
    avg m s a = (∑ i ∈ s, (m i:ℝ))⁻¹ • ∑ i ∈ s, (m i:ℝ) • a i := rfl

theorem congr (m : ι → ℕ) (h : ∀ i ∈ s, a i = b i) : avg m s a = avg m s b := by
  rw [apply,apply]
  congr 1
  exact sum_congr rfl fun i hi => by rw [h i hi]

theorem total_pos (p : ∀ i, 0 < m i) (n : s.Nonempty) : 0 < ∑ i ∈ s, (m i:ℝ) :=
  sum_pos (fun i _ => Nat.cast_pos.mpr (p i)) n

theorem of_const (p : ∀ i, 0 < m i) (n : s.Nonempty) (v : V) :
    avg m s (fun _ => v) = v := by
  rw [apply,← sum_smul,inv_smul_smul₀ (total_pos p n).ne']

theorem sub_const (p : ∀ i, 0 < m i) (n : s.Nonempty) (a : ι → V) (v : V) :
    avg m s (fun i => a i - v) = avg m s a - v :=
  (map_sub (avg m s) a (fun _ => v)).trans (by rw [of_const p n])

theorem norm_le (p : ∀ i, 0 < m i) (n : s.Nonempty) {r : ℝ} (b : ∀ i ∈ s, ‖a i‖ ≤ r) :
    ‖avg m s a‖ ≤ r := by
  rw [apply,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (total_pos p n)).le,inv_mul_le_iff₀ (total_pos p n),
    sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (b _ hi) (Nat.cast_nonneg _)

theorem reindex {l : κ → ℕ} {t : Finset κ} {b : κ → V} (e : ι ≃ κ)
    (h : ∀ i, i ∈ s ↔ e i ∈ t) (w : ∀ i, m i = l (e i)) (r : ∀ i ∈ s, a i = b (e i)) :
    avg m s a = avg l t b := by
  have k {A : Type} [AddCommMonoid A] {f : ι → A} {g : κ → A}
      (u : ∀ i ∈ s, f i = g (e i)) : ∑ i ∈ s, f i = ∑ j ∈ t, g j :=
    sum_bij' (fun i _ => e i) (fun j _ => e.symm j) (fun i => (h i).mp)
      (fun j hj => (h _).mpr (by rwa [e.apply_symm_apply]))
      (fun i _ => e.symm_apply_apply i) (fun j _ => e.apply_symm_apply j) u
  rw [apply,apply]
  suffices a' : ∑ i ∈ s, (m i:ℝ) = ∑ j ∈ t, (l j:ℝ) by
    rw [a']
    congr 1
    exact k fun i hi => by rw [w,r i hi]
  exact k fun i _ => by rw [w]

theorem flatten [Fintype ι] [DecidableEq κ] {l : κ → ℕ} {t : Finset κ} (f : ι → κ)
    (h : ∀ i, i ∈ s ↔ f i ∈ t) (p : ∀ j, 0 < l j)
    (r : ∀ j, l j = ∑ i ∈ univ.filter (fun i => f i = j), m i) (a : ι → V) :
    avg m s a = avg l t (fun j => avg m (univ.filter (fun i => f i = j)) a) := by
  have e {A : Type} [AddCommMonoid A] (g : ι → A) :
      ∑ i ∈ s, g i = ∑ j ∈ t, ∑ i ∈ univ.filter (fun i => f i = j), g i := by
    rw [← sum_fiberwise_of_maps_to (fun i => (h i).mp) g]
    apply sum_congr rfl
    intro j hj
    congr 1
    ext i
    simp only [mem_filter,mem_univ,true_and,h]
    exact ⟨And.right,fun w => ⟨w.symm ▸ hj,w⟩⟩
  have d (j : κ) : (l j:ℝ) = ∑ i ∈ univ.filter (fun i => f i = j), (m i:ℝ) := by
    rw [r j,Nat.cast_sum]
  rw [apply,apply,e (fun i => (m i:ℝ)),e (fun i => (m i:ℝ) • a i)]
  simp_rw [← d]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [apply,← d,smul_inv_smul₀ (Nat.cast_pos.mpr (p j)).ne']

theorem deriv {Γ X : Type} [Group Γ] [MulAction Γ X] {D : ClosedHermitianForm Γ X} {x : X}
    {f : ι → X → ℝ} {d : ι → Covec D.E} (m : ι → ℕ) (s : Finset ι)
    (h : ∀ i ∈ s, Deriv D (f i) (d i) x) :
    Deriv D (fun y => avg m s (fun i => f i y)) (avg m s d) x := by
  exact (Deriv.sum (a := fun i z => (m i:ℝ)*f i z) (l := fun i => (m i:ℝ) • d i)
    (fun i hi => (h i hi).scale _)).scale _

end avg

end Tilt
end SphereIntegrality
end
