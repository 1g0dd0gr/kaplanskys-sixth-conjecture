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

public import LeanK6.Rigidity.Pentagon.Roads

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms.Refinement
open LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.Statements.Boundary LeanK6.TraceBounds.AntipodeTrace Unpack
open DiskBraids DiskBraids.Cable Moduli BoundaryRigidity
open scoped unitInterval TensorProduct CategoryTheory.Prod

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  (sem : Semisimple (u.T.comp D.disk))
variable {i : (pieces C T 4).index} (hi : hits C T 4 (tally p) i)
local notation "M₃" => RibbonOperators.merge C T i
local notation "H" => merge_hits C T i hi
local notation "W" => invSpace (Action.src (multiAction C T 4) i)

def approach (b : Fin 5) : Disk p.length :=
  (glue_cell C T i b (hit_length 4 hi)).choose

theorem approach_shape (b : Fin 5) :
    GlueTrack C T i b p.length (approach hi b) :=
  (glue_cell C T i b (hit_length 4 hi)).choose_spec.1

def regroup (b : Fin 5) :
    Label.X (wordOf C (rows C T 4 i)) ≃ₗ[ℂ] Label.X (wordOf C (rows C T 3 (M₃ b))) :=
  ((joinRows C T 4 i).symm.trans (glueRaw C T i b)).trans (joinRows C T 3 (M₃ b))

theorem tracking (b : Fin 5) :
    Tracks C T (approach hi b) (regroup (C := C) (T := T) (i := i) b) := by
  intro z
  obtain ⟨w,rfl⟩ := (joinRows C T 4 i).surjective z
  simpa only [approach,regroup,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] using
    (glue_cell C T i b (hit_length 4 hi)).choose_spec.2 w

def assemble (b : Fin 5) (c : Arrival C T p 3 (M₃ b)) : Arrival C T p 4 i where
  size := hit_length 4 hi
  braid := c.braid * approach hi b
  F := (regroup b).trans c.F
  track := (tracking hi b).cat c.track

theorem assemble_fiber (b : Fin 5) (c : Arrival C T p 3 (M₃ b)) (w : W) :
    (assemble hi b c).fiber w = c.fiber (RibbonOperators.glue C T i b w) := by
  apply Subtype.ext
  rw [Arrival.read,Arrival.read]
  change c.F (joinRows C T 3 _ (glueRaw C T i b
    ((joinRows C T 4 i).symm (joinRows C T 4 i w.val)))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

omit [NeZero r] in
theorem assemble_mark (b : Fin 4) (c : Arrival C T p 3 (M₃ b.castSucc)) :
    orderedMark D (assemble hi b.castSucc c) = orderedMark D c := by
  have bb : b.castSucc.val ≠ 4 := by simpa only [Fin.val_castSucc] using b.isLt.ne
  have a := approach_shape hi b.castSucc
  rw [GlueTrack,ite_eq_right bb] at a
  change (D.at (c.braid * approach hi b.castSucc)).comp _ = _
  rw [a,mul_one]
  rfl

theorem assemble_last (c : Arrival C T p 3 (M₃ 4)) (g : Twisted 3 r) :
    orderedMark D (assemble hi 4 c) (centralHom hi r (route r 4 g)) =
      orderedMark D c (centralHom (H 4) r g) := by
  rw [ordered_restrict,ordered_restrict]
  change D.at (c.braid * approach hi 4) (wordBand 4 hi (route r 4 g)) =
    D.at c.braid (wordBand 3 (H 4) g)
  rw [D.at_mul]
  exact last_key (M := spheres r) D i hi (approach hi 4) (approach_shape hi 4)
    (H 4) c.braid g

end LeanK6.Divisibility.RootForms.Refinement
end
