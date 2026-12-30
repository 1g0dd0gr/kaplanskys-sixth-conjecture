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
public import LeanK6.SphereIntegrality.ComplexAnalysis.Arc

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
open Metric Set Module Matrix
open scoped Classical ContDiff
namespace ComplexAnalysis
variable {ι : Type} [Fintype ι] {k : ℕ} {u w : ι → ℂ}

def fit (k : ℕ) (a b : ℕ → ℂ) (z : ℂ) :=
  ∑ j : Fin k, z^j.val * ((hankel k a).cramer (fun i => b i.val) j)

theorem recover_square {u w : Fin k → ℂ} (r : (hankel k (sums u w)).det ≠ 0)
    (d : Fin k → ℂ) (i : Fin k) :
    fit k (sums u w) (sums u (w*d)) (u i) = (hankel k (sums u w)).det * d i := by
  let B := (powers k u)ᵀ * diagonal w
  let H := hankel k (sums u w)
  have p : H = B * powers k u := hankel_factor _ _ _
  have l : Function.Injective B.mulVec := by
    rw [mulVec_injective_iff_isUnit,isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    intro t
    apply r
    change H.det = 0
    rw [p,det_mul,t,zero_mul]
  have q : (fun j : Fin k => sums u (w*d) j.val) = B *ᵥ d := by
    funext j
    unfold B
    rw [← mulVec_mulVec,mulVec,dotProduct,sums]
    apply Finset.sum_congr rfl
    intro a _
    rw [transpose_apply,powers,of_apply,mulVec_diagonal,Pi.mul_apply,mul_comm]
  have eq : powers k u *ᵥ H.cramer (B *ᵥ d) = H.det • d := by
    apply l
    rw [mulVec_mulVec,← p,mulVec_cramer,mulVec_smul]
  rw [fit,q]
  exact congrFun eq i

theorem sums_reindex (e : Fin k ≃ ι) (u w : ι → ℂ) :
    sums u w = sums (u ∘ e) (w ∘ e) := by
  funext j
  exact (e.sum_comp (fun i => w i * u i ^ j)).symm

theorem recover_fit (a : Fintype.card ι = k) (r : (hankel k (sums u w)).det ≠ 0)
    (d : ι → ℂ) (i : ι) :
    fit k (sums u w) (sums u (w*d)) (u i) = (hankel k (sums u w)).det * d i := by
  let e := (Fintype.equivFinOfCardEq a).symm
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [sums_reindex e u w] at r ⊢
  rw [sums_reindex e u (w*d)]
  exact recover_square r (d ∘ e) j

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}

theorem hol_fit {a b : E → ℕ → ℂ} {v : E → ℂ} (ha : ∀ j, Hol (fun y => a y j) x)
    (hb : ∀ j, Hol (fun y => b y j) x) (hv : Hol v x) (k : ℕ) :
    Hol (fun y => fit k (a y) (b y) (v y)) x := by
  simp only [fit,cramer_apply]
  apply Hol.sum
  intro j _
  refine (hv.pow _).mul (Hol.det ?_)
  intro i l
  by_cases d : l = j
  · subst l
    simp only [updateCol_self]
    exact hb _
  simp only [updateCol_ne d]
  exact ha _

theorem support_det (a : Fintype.card ι = k) (r : (hankel k (sums u w)).det ≠ 0) (z : ℂ) :
    (hankel k (fun j => sums u w (j+1) - z*sums u w j)).det = 0 ↔ ∃ i, u i = z := by
  have m : (fun j => sums u w (j+1) - z*sums u w j) = sums u (fun i => w i * (u i-z)) := by
    funext j
    simp only [sums,Finset.mul_sum,← Finset.sum_sub_distrib,pow_succ]
    apply Finset.sum_congr rfl
    intro _ _
    ring
  obtain ⟨h,b⟩ := (hankel_exact a).mp r
  rw [m,← not_iff_not,← ne_eq,hankel_exact a]
  simp only [h,ne_eq,mul_eq_zero,not_or,sub_eq_zero,not_exists,true_and]
  exact ⟨fun t i => (t i).2,fun t i => ⟨b i,t i⟩⟩

end ComplexAnalysis

end Tilt
end SphereIntegrality
end
