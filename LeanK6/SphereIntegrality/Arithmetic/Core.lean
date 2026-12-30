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

public import LeanK6.SphereIntegrality.Arithmetic.Ball
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Open normal congruence subgroups. The arbitrary initial basis need
not be integral: taking normal cores avoids choosing a lattice.
Each finite congruence quotient avoids every sufficiently large prime,
with one cutoff independent of the depth of the congruence. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

namespace Congruence
variable {G I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Fintype I] [DecidableEq I] {l : ℕ} [Fact l.Prime]
  (ρ : G →* Matrix I I (PadicAlgCl l)) (c : Continuous ρ)

structure Radius where
  val : ℝ
  pos : 0 < val
  le : val ≤ 1

def first : Radius := ⟨1,zero_lt_one,le_rfl⟩

theorem near_open (d : Radius) (c : Continuous ρ) :
    IsOpen {g | Near d.val (ρ g)} := by
  have eq : {g | Near d.val (ρ g)} =
      ⋂ i : I, ⋂ j : I, {g | ‖(ρ g - 1) i j‖ < d.val} := by
    ext g
    simp only [Set.mem_setOf_eq,Set.mem_iInter,Near,Tiny]
  rw [eq]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  exact isOpen_lt (((c.sub continuous_const).matrix_elem i j).norm) continuous_const

def level (c : Continuous ρ) (d : Radius) : OpenSubgroup G where
  carrier := {g | Near d.val (ρ g) ∧ Near d.val (ρ g⁻¹)}
  one_mem' := by rw [Set.mem_setOf_eq,inv_one,map_one]; exact ⟨Near.one d.pos,Near.one d.pos⟩
  mul_mem' := by
    intro x y hx hy
    rw [Set.mem_setOf_eq,mul_inv_rev,map_mul,map_mul]
    exact ⟨Near.mul d.pos d.le hx.1 hy.1,Near.mul d.pos d.le hy.2 hx.2⟩
  inv_mem' := by
    intro x hx
    rw [Set.mem_setOf_eq,inv_inv]
    exact ⟨hx.2,hx.1⟩
  isOpen' := (near_open ρ d c).inter ((near_open ρ d c).preimage continuous_inv)

variable [CompactSpace G]

def deep (c : Continuous ρ) (d : Radius) : OpenNormalSubgroup G :=
  let H := level ρ c d
  letI : H.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  { toSubgroup := H.toSubgroup.normalCore
    isOpen' := Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (H.toSubgroup.normalCore_isClosed H.isClosed) }

include c

theorem deep_le (d : Radius) : (deep ρ c d).toSubgroup ≤ (deep ρ c first).toSubgroup := by
  intro g hg x
  exact ⟨fun i j => ((hg x).1 i j).trans_le d.le, fun i j => ((hg x).2 i j).trans_le d.le⟩

theorem raised {g : G} {r : ℕ} (h : l.Coprime r) (d : Radius)
    (h1 : g ∈ deep ρ c first) (hd : g^r ∈ deep ρ c d) : g ∈ deep ρ c d := by
  intro x
  have power : x * g^r * x⁻¹ = (x * g * x⁻¹)^r := by
    clear hd h
    induction r with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,pow_succ,← ih]
      simp only [mul_assoc,inv_mul_cancel_left]
  have t : x * g^r * x⁻¹ ∈ level ρ c d := hd x
  change Near d.val (ρ (x * g^r * x⁻¹)) ∧ Near d.val (ρ (x * g^r * x⁻¹)⁻¹) at t
  rw [power,← inv_pow,map_pow,map_pow] at t
  exact ⟨recover (h1 x).1 h d.pos t.1, recover (h1 x).2 h d.pos t.2⟩

theorem prime_quotient (d : Radius) (r : ℕ) [pr : Fact r.Prime]
    (hr : l < r) (large : Nat.card (G ⧸ (deep ρ c first).toSubgroup) < r) :
    ¬ r ∣ Nat.card (G ⧸ (deep ρ c d).toSubgroup) := by
  intro bad
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' r bad
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (deep ρ c d).toSubgroup y
  have p : g^r ∈ deep ρ c d := by
    apply (QuotientGroup.eq_one_iff (N:=(deep ρ c d).toSubgroup) _).mp
    change QuotientGroup.mk' (deep ρ c d).toSubgroup (g^r) = 1
    rw [map_pow,← hy,pow_orderOf_eq_one]
  let z := QuotientGroup.mk' (deep ρ c first).toSubgroup g
  have hz : z^r = 1 := by
    unfold z
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (deep_le ρ c d p)
  have hz1 : z = 1 := by
    rcases (Nat.dvd_prime pr.out).mp (orderOf_dvd_iff_pow_eq_one.mpr hz) with h|h
    · exact orderOf_eq_one_iff.mp h
    · have t := orderOf_dvd_natCard z
      rw [h] at t
      exact False.elim (large.not_ge (Nat.le_of_dvd Nat.card_pos t))
  have small : g ∈ deep ρ c first :=
    (QuotientGroup.eq_one_iff (N := (deep ρ c first).toSubgroup) g).mp hz1
  have hg : g ∈ deep ρ c d := raised ρ c
    ((Nat.coprime_primes (Fact.out : l.Prime) pr.out).mpr hr.ne) d small p
  have foo : QuotientGroup.mk' (deep ρ c d).toSubgroup g = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hg
  rw [foo,orderOf_one] at hy
  exact pr.out.ne_one hy.symm

end Congruence
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
