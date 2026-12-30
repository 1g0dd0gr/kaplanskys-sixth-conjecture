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

public import LeanK6.Rigidity.AnnularTwists.LoopClass

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 7800
set_option maxRecDepth 5600

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval OnePoint

open LeanK6.PeriodMaps.Atlas
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open Rotate Latitude

variable {n : ℕ}

theorem as_cut {S : Finset (Fin n)} {a : ℝ} (ha : 0 < a) (x : Cell (regions S 0 a))
    (c : Path (origin n) x.val) :
    ∃ A : LabeledCut n, A.side = S ∧
      readOrdered c * readOrdered (rigid S 0 x) * (readOrdered c)⁻¹ = A.motion.1.val := by
  obtain ⟨g,hg,k⟩ := rigid_conjugator S 0 ha x c
  have hs : S.card ≤ n := by simpa only [Fintype.card_fin] using! S.card_le_univ
  refine ⟨LabeledCut.first g S.card hs,?_,?_⟩
  · ext i
    rw [LabeledCut.first_mem]
    have e := hg ((positions n g).symm i)
    rw [Equiv.apply_symm_apply] at e
    simpa only [blockSet,Finset.mem_filter,Finset.mem_univ,true_and,PointCollisions.inside,
      zero_add,Nat.zero_le] using! e
  rw [LabeledCut.strands]
  exact k

variable {α : Type*} (p : List α)

theorem cut_read (a : Path (Start p) (Start p)) {S : Finset (Fin p.length)}
    {s : ℝ} (hs : 0 < s) (z : Cell (regions S 0 s))
    (c : Path (origin p.length) z.val) (j : ℤ)
    (e : readOrdered (a.map continuous_fst) =
      readOrdered c * (readOrdered (rigid S 0 z)) ^ j * (readOrdered c)⁻¹) :
    ∃ A : LabeledCut p.length, A.side = S ∧ FramedLifts.forget p (readLoop p a) =
      orderedIn p (A.motion.1 ^ (-j)) := by
  obtain ⟨A,hA,he⟩ := as_cut hs z c
  refine ⟨A,hA,Subtype.ext ?_⟩
  rw [loop_forget,e,← conj_zpow,he,← zpow_neg]
  rfl

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
