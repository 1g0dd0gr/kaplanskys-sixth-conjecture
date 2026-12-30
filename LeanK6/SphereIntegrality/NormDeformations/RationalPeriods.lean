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
public import LeanK6.SphereIntegrality.WeightProfiles.BranchCover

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
open Module Finset
open scoped Classical

namespace RationalPeriods
variable {ι : Type} {ε : ℝ}

theorem tune (B : Basis ι ℚ ℝ) (C : Finset ℝ) (e : 0 < ε) :
    ∃ q : ι → ℚ, ∀ x ∈ C, |(B.constr ℚ (fun i => (q i : ℝ))) x - x| ≤ ε := by
  have a (x : ℝ) : Continuous (fun f : ι → ℝ => |(B.constr ℚ f) x - x|) := by
    simp only [Basis.constr_apply,Finsupp.sum,Rat.smul_def]
    fun_prop
  have b : ∀ᶠ f in 𝓝 (B : ι → ℝ), ∀ x ∈ C, |(B.constr ℚ f) x - x| ≤ ε := by
    apply (eventually_all_finset C).mpr
    intro x _
    have k : B.constr ℚ B = (LinearMap.id : ℝ →ₗ[ℚ] ℝ) := B.constr_self ℚ LinearMap.id
    exact ((a x).continuousAt.eventually (gt_mem_nhds
      (by simpa only [k,LinearMap.id_apply,sub_self,abs_zero] using e))).mono fun _ h => h.le
  have r : DenseRange (fun q : ι → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap (f := fun (_ : ι) (r : ℚ) => (r : ℝ)) (fun _ => Rat.denseRange_cast)
  exact r.mem_nhds b

theorem clear_denominators (C : Finset ℝ) (m : ℝ → ℚ) :
    ∃ P > 0, ∀ x ∈ C, Cong P (m x) 0 := by
  let n := ∏ x ∈ C, (m x).den
  have p : 0 < n := prod_pos (fun _ _ => Rat.den_pos _)
  refine ⟨(n:ℝ)⁻¹,by positivity,fun x hx => ?_⟩
  obtain ⟨k,hk⟩ : (m x).den ∣ n := dvd_prod_of_mem (fun y => (m y).den) hx
  have d : 0 < (m x).den := Rat.den_pos _
  have z : (0:ℝ) < n := by exact_mod_cast p
  have u : (n:ℝ) = ((m x).den:ℝ) * k := by exact_mod_cast hk
  refine ⟨(m x).num * k,?_⟩
  rw [sub_zero,Int.cast_mul,Int.cast_natCast,← div_eq_mul_inv,eq_div_iff z.ne',u,← mul_assoc]
  congr 1
  symm
  exact_mod_cast (div_eq_iff (show ((m x).den:ℚ) ≠ 0 by positivity)).mp (Rat.num_div_den _)

theorem approximate (C : Finset ℝ) (e : 0 < ε) :
    ∃ (P : ℝ) (L : ℝ →ₗ[ℚ] ℝ), 0 < P ∧
      ∀ x ∈ C, Cong P (L x) 0 ∧ |L x - x| ≤ ε := by
  let B := Basis.ofVectorSpace ℚ ℝ
  obtain ⟨q,k⟩ := tune B C e
  let M := B.constr ℚ q
  let L := B.constr ℚ (fun i => (q i : ℝ))
  have w : L = (Algebra.linearMap ℚ ℝ).comp M := by
    apply B.ext
    intro i
    simp [L,M,Basis.constr_basis]
  obtain ⟨P,p,r⟩ := clear_denominators C M
  refine ⟨P,L,p,fun x h => ⟨?_,k _ h⟩⟩
  rw [w,LinearMap.comp_apply]
  simpa only [Algebra.linearMap_apply,eq_ratCast] using r x h

end RationalPeriods

end Tilt
end SphereIntegrality
end
