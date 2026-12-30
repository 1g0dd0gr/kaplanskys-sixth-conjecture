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

public import LeanK6.Rigidity.OrderedConfigurations.Ends

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 6200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Ordered
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo SphericalChart
open LeanK6.PeriodMaps.Puncture.Forget
open scoped Classical

variable {m n r : ℕ}

variable {l t : ℕ}

theorem adjacent (h : l < m) {x : Disk (m+1)} (hx : x ∈ ordered (m+1))
    (c : Commute x (gen (m+1) l)) :
    IsConj (carry x ⟨l,by omega⟩) (carry x ⟨l+1,by omega⟩) := by
  let j : Fin (m+1) := ⟨l+1,by omega⟩
  have f : (positions (m+1) (gen (m+1) l))⁻¹ j = ⟨l,by omega⟩ :=
    Fin.ext ((step_index h j).trans (jump_next l))
  have e := carry_conj (gen (m+1) l) hx j
  rw [f,c.symm.eq,mul_inv_cancel_right] at e
  exact isConj_iff.mpr ⟨_,e.symm⟩

theorem inside {q : ℕ} (ht : t ≤ m) (h : q ≤ t) :
    IsConj (twist m t (m-t) * (twist m 0 m)⁻¹)
      (carry (twist (m+1) 0 (t+1)) ⟨q,by omega⟩) := by
  induction q with
  | zero =>
    rw [← complementary ht]
    exact IsConj.refl _
  | succ q ih =>
    exact (ih (by omega)).trans (adjacent (by omega) (twist_pure _ _ _)
      (commute_twist_gen (by omega) (by omega) (by omega)))

theorem outside {q : ℕ} (ht : t ≤ q) (h : q ≤ m) :
    IsConj (twist m 0 t) (carry (twist (m+1) 0 t) ⟨q,by omega⟩) := by
  induction h using Nat.decreasingInduction with
  | self =>
    rw [← carry_initial (l:=0) (t:=t) (by omega : 0+t ≤ m)]
    exact IsConj.refl _
  | of_succ q h ih =>
    have c : Commute (twist (m+1) 0 t) (gen (m+1) q) :=
      (commute_twist fun j _ _ => ((relations _).far j q (by omega)).symm).symm
    exact (ih (by omega)).trans (adjacent h (twist_pure _ _ _) c).symm

theorem shifted (h : l+t ≤ n) : IsConj (twist n 0 t) (twist n l t) := by
  induction l with
  | zero => exact IsConj.refl _
  | succ l ih =>
    refine (ih (by omega)).trans (IsConj.symm (isConj_iff.mpr ⟨over n l t,?_⟩))
    apply LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.Ordered.Cluster.move_twist
    intro j hj ht
    rw [MulAut.conj_apply,over_shift (by omega) hj ht,mul_inv_cancel_right]

theorem carry_round {b : ordered (m+1)} (hx : b ∈ round (m+1)) (k : Fin (m+1)) :
    ∃ a : ordered m, a ∈ round m ∧
      (carry b.val k = a.val ∨ carry b.val k = a.val * (twist m 0 m)⁻¹) := by
  obtain ⟨g,l,t,h,eq⟩ := hx
  have j : IsConj (twist (m+1) 0 t) b.val :=
    (shifted h).trans (isConj_iff.mpr ⟨g,eq.symm⟩)
  obtain ⟨u,e⟩ := isConj_iff.mp j
  let v := (positions _ u)⁻¹ k
  have c : IsConj (carry (twist (m+1) 0 t) v) (carry b.val k) :=
    isConj_iff.mpr ⟨_,(carry_conj u (twist_pure _ _ _) k).symm.trans (congrArg (carry · k) e)⟩
  rcases le_or_gt t v.val with hv|hv
  · obtain ⟨w,hw⟩ := isConj_iff.mp
      ((outside (m:=m) hv (by omega)).trans c)
    exact ⟨⟨_,orderedNormal.conj_mem _ (twist_pure _ _ _) w⟩,⟨w,0,t,by omega,rfl⟩,Or.inl hw.symm⟩
  · obtain _|t := t
    · omega
    obtain ⟨w,hw⟩ := isConj_iff.mp
      ((inside (m:=m) (q:=v.val) (t:=t) (by omega) (by omega)).trans c)
    refine ⟨⟨_,orderedNormal.conj_mem _ (twist_pure _ _ _) w⟩,⟨w,t,m-t,by omega,rfl⟩,
      Or.inr ?_⟩
    rw [← hw,← mul_assoc,mul_assoc _ (_⁻¹),((full_central _).inv_left.inv_right).eq]
    exact (mul_assoc _ _ _).symm

theorem carry_ordered (k : Fin (m+1)) {x : Disk (m+1)} (hx : x ∈ ordered (m+1)) :
    carry x k ∈ ordered m := by
  change x ∈ Subgroup.closure (Group.conjugatesOfSet (squares (m+1))) at hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨_,⟨i,rfl⟩,hc⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨g,rfl⟩ := isConj_iff.mp hc
    change carry (g * gen (m+1) i ^ 2 * g⁻¹) k ∈ ordered m
    by_cases hi : i+2 ≤ m+1
    · rw [← twist_two]
      let y : ordered (m+1) := ⟨_,orderedNormal.conj_mem _ (twist_pure (m+1) i 2) g⟩
      have h : y ∈ round (m+1) := ⟨g,i,2,hi,rfl⟩
      obtain ⟨a,_,h|h⟩ := carry_round h k
      · exact h.symm ▸ a.property
      · exact h.symm ▸ (ordered m).mul_mem a.property ((ordered m).inv_mem (twist_pure _ _ _))
    · rw [(DiskBraids.relations (m+1)).small i (by omega),one_pow,mul_one,mul_inv_cancel,carry_one]
      exact (ordered m).one_mem
  | one =>
    rw [carry_one]
    exact (ordered m).one_mem
  | mul x y hx hy a b =>
    rw [carry_pure hx]
    exact (ordered m).mul_mem a b
  | inv x hx a =>
    have e := carry_pure hx x⁻¹ k
    rw [mul_inv_cancel,carry_one] at e
    rw [eq_inv_of_mul_eq_one_right e.symm]
    exact (ordered m).inv_mem a

end LeanK6.Divisibility.Ordered
end

