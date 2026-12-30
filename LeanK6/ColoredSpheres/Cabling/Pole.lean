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

public import LeanK6.ColoredSpheres.Cabling.Rotation
public import LeanK6.Rigidity.Cohomology.Sphere.RightTurn
public import LeanK6.Rigidity.Cohomology.Sphere.Central
public import LeanK6.Rigidity.Cohomology.Geometry.GeoEndpoints

@[expose] public section

/-! §4.1. The loop of one mark around all the others, in terms of the
twists about consecutive marks. It is the element of the disk group
which has to become trivial when the disk is closed to a sphere. -/
noncomputable section
namespace LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps.Sphere.Geo LeanK6.PeriodMaps.Puncture LeanK6.PeriodMaps.Puncture.Forget

theorem ordered_positions {m : ℕ} {b : Disk m} (h : b ∈ ordered m) : positions m b = 1 := by
  have le : ordered m ≤ (positions m).ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,MonoidHom.mem_ker,map_pow]
    by_cases hi : i+1 < m
    · rw [edge_project ⟨i,hi⟩,pow_two]
      exact Equiv.swap_mul_self _ _
    · rw [(relations m).small i (by omega),map_one,one_pow]
  exact MonoidHom.mem_ker.mp (le h)

/-- The loop of the last strand around the strands before it. -/
theorem below_split {m k : ℕ} (h : k < m) :
    over m 0 k * under m 0 k = twist m 0 (k+1) * (twist m 0 k)⁻¹ := by
  have t := LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.Ordered.Cluster.right_twist (m := m) (i := k) (t := k) h le_rfl
  have e : twist m 0 (k+1) = under m 0 k * twist m 0 k * over m 0 k := by
    rw [twist,show 0+1 = 1 from rfl,← t]
    simp only [mul_assoc,mul_inv_cancel_left]
  have c : Commute (twist m 0 (k+1)) (over m 0 k) :=
    commute_over fun j _ hj => commute_twist_gen (by omega) (by omega) (by omega)
  rw [eq_mul_inv_iff_mul_eq]
  have q : over m 0 k * (under m 0 k * twist m 0 k * over m 0 k) =
      twist m 0 (k+1) * over m 0 k := by rw [← e]; exact c.eq.symm
  rw [← mul_left_inj (over m 0 k),← q]
  simp only [mul_assoc]

/-- The twist about all marks but one, passing on one side of it. -/
theorem exists_pole (n t : ℕ) : ∀ k (h : k+t+1 = n), ∃ g : Disk n,
    positions n g ⟨n-1,by omega⟩ = ⟨k,by omega⟩ ∧
    twist n 0 n * (g * twist n 0 (n-1) * g⁻¹)⁻¹ =
      (over n 0 k * under n 0 k) * (under n k t * over n k t) := by
  induction t with
  | zero =>
    intro k h
    have e : n-1 = k := by omega
    refine ⟨1,by rw [map_one]; exact Fin.ext e,?_⟩
    rw [below_split (by omega),show k+1 = n by omega,e,one_mul,inv_one,mul_one]
    simp only [under,over,mul_one]
  | succ t ih =>
    intro k h
    obtain ⟨g,hg,eq⟩ := ih (k+1) (by omega)
    let a : Edge n := ⟨k,by omega⟩
    refine ⟨(gen n k)⁻¹ * g,?_,?_⟩
    · rw [map_mul,Equiv.Perm.mul_apply,hg,map_inv,edge_project a]
      change a.s⁻¹ a.r = a.l
      rw [Equiv.Perm.inv_eq_iff_eq]
      exact a.s_l.symm
    · have c : Commute (twist n 0 n) (gen n k)⁻¹ := full_central _
      calc
        twist n 0 n * ((gen n k)⁻¹ * g * twist n 0 (n-1) * ((gen n k)⁻¹ * g)⁻¹)⁻¹ =
          (twist n 0 n * (gen n k)⁻¹) * (g * twist n 0 (n-1) * g⁻¹)⁻¹ * gen n k := by group
        _ = (gen n k)⁻¹ * (twist n 0 n * (g * twist n 0 (n-1) * g⁻¹)⁻¹) * gen n k := by
          rw [c.eq]; simp only [mul_assoc]
        _ = _ := by
          rw [eq,over_last,under_last,Nat.zero_add,under,over]
          simp only [mul_assoc,inv_mul_cancel_left]

theorem below_pure {m k : ℕ} (h : k < m) : over m 0 k * under m 0 k ∈ ordered m := by
  rw [below_split h]
  exact (ordered m).mul_mem (twist_pure _ _ _) ((ordered m).inv_mem (twist_pure _ _ _))

variable {n r : ℕ}

/-- The motion of the mark k around all the others, turning its frame
twice backwards. -/
def poleMotion (n k : ℕ) (h : k < n) : Motion n :=
  (⟨(over n 0 k * under n 0 k) * (under n k (n-k-1) * over n k (n-k-1)),
    (ordered n).mul_mem (below_pure h) (around_pure _ _ _)⟩,
    fun j => if j.val = k then Multiplicative.ofAdd (-2) else 1)

theorem pole_form (k : ℕ) (h : k < n) :
    geo r n 0 (k+1) * (geo r n 0 k)⁻¹ * (geo r n k n * (geo r n (k+1) n)⁻¹) =
      QuotientGroup.mk' _ (poleMotion n k h) := by
  simp only [geo,← map_inv,← map_mul]
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    change twist n 0 (k+1-0) * (twist n 0 (k-0))⁻¹ *
      (twist n k (n-k) * (twist n (k+1) (n-(k+1)))⁻¹) = _
    have a := around_split (m := n) k (n-k-1)
    rw [show n-k-1+1 = n-k by omega] at a
    change _ = (over n 0 k * under n 0 k) * (under n k (n-k-1) * over n k (n-k-1))
    rw [below_split h,a]
    rfl
  · funext j
    change span n 0 (k+1) j * (span n 0 k j)⁻¹ * (span n k n j * (span n (k+1) n j)⁻¹) =
      if j.val = k then Multiplicative.ofAdd (-2) else 1
    have b := j.isLt
    simp only [span]
    split_ifs <;> first | omega | rfl

end LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
end
