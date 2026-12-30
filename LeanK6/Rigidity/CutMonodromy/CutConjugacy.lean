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

public import LeanK6.Rigidity.CutMonodromy.CutMotion

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6900
set_option synthInstance.maxHeartbeats 180000

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Filter Set Metric Topology
open scoped Classical BigOperators Topology
open LeanK6.PeriodMaps.Atlas PathClasses
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open ColoredDisk ColoredDisk.FramedLifts Geo.Latitude
open LocalSystems.Arithmetic.Curve

namespace LabeledCut
variable {n : ℕ}

theorem prefix_commutes {k : ℕ} (hk : k ≤ n) (σ : Perm n)
    (same : ∀ i, (σ i).val < k ↔ i.val < k) :
    Commute (twist n 0 k) (positive σ) := by
  induction H : (inversions σ).card using Nat.strong_induction_on generalizing σ with
  | ind m ih =>
    subst m
    by_cases d : ∃ a, desc σ a
    · obtain ⟨a,ha⟩ := d
      have side : a.i+1 < k ∨ k ≤ a.i := by
        have l : (σ a.l).val < k ↔ a.i < k := same a.l
        have r : (σ a.r).val < k ↔ a.i+1 < k := same a.r
        change (σ a.r).val < (σ a.l).val at ha
        omega
      have hs (i : Fin n) : ((σ * a.s) i).val < k ↔ i.val < k := by
        rw [Equiv.Perm.mul_apply,same,Edge.s,Equiv.swap_apply_def]
        have l : a.l.val = a.i := rfl
        have r : a.r.val = a.i+1 := rfl
        split_ifs <;> omega
      rw [positive.rule _ a ha]
      apply (ih _ (drop σ a ha) (σ * a.s) hs rfl).mul_right
      rcases side with hi|hi
      · exact commute_twist_gen (by omega) (by omega) (by omega)
      · exact (commute_twist fun j _ hj =>
          ((DiskBraids.relations n).far j a.i (by omega)).symm).symm
    · rw [no_desc _ d,positive.one]
      exact Commute.one_right _

theorem same_prefix {k : ℕ} (hk : k ≤ n) (a b : Disk n)
    (same : (first a k hk).side = (first b k hk).side) :
    ∃ g : Disk n, positions n g = 1 ∧
      (first a k hk).motion = conjMotion g (first b k hk).motion := by
  let σ := (positions n b)⁻¹ * positions n a
  have hs (i : Fin n) : (σ i).val < k ↔ i.val < k := by
    have e := (first_mem b k hk (positions n a i)).symm
    rw [← same,first_mem,Equiv.symm_apply_apply] at e
    exact e
  let c := positive σ
  let g := a * c⁻¹ * b⁻¹
  have pg : positions n g = 1 := by
    simp only [g,c,map_mul,map_inv,positions_positive,σ,mul_inv_rev]
    group
  refine ⟨g,pg,Prod.ext (Subtype.ext ?_) ?_⟩
  · change (first a k hk).motion.1.val = g * (first b k hk).motion.1.val * g⁻¹
    rw [strands,strands]
    change a * twist n 0 k * a⁻¹ = g * (b * twist n 0 k * b⁻¹) * g⁻¹
    have ag : a = g*b*c := by dsimp [g]; group
    have hc : Commute (twist n 0 k) c := prefix_commutes hk σ hs
    rw [ag]
    calc
      _ = g*b * twist n 0 k * c * (g*b*c)⁻¹ := by
        rw [mul_assoc (g*b),hc.symm.eq,← mul_assoc]
      _ = _ := by group
  · funext i
    change (first a k hk).motion.2 i =
      (first b k hk).motion.2 ((positions n g).symm i)
    rw [pg]
    change _ = (first b k hk).motion.2 i
    rw [frames,frames,same]

theorem same_side (A B : LabeledCut n) (same : A.side = B.side) :
    ∃ g : Disk n, positions n g = 1 ∧ A.motion = conjMotion g B.motion := by
  obtain ⟨a,ha⟩ := A.straighten
  obtain ⟨b,hb⟩ := B.straighten
  have sides := (A.side_eq_of_motion ha).symm.trans
    (same.trans (B.side_eq_of_motion hb))
  have width := A.card.symm.trans ((congrArg Finset.card same).trans B.card)
  rw [ha,hb]
  clear ha hb
  generalize A.width_le = h₁ at *
  generalize B.width_le = h₂ at *
  revert h₁
  rw [width]
  intro h₁ side'
  exact same_prefix h₁ a b side'

end LabeledCut

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
