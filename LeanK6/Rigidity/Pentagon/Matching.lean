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
public import LeanK6.Rigidity.Pentagon.Equality
public import LeanK6.Rigidity.Pentagon.Regroup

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


local notation "h₃" => (by decide : 2 ≤ 3)
local notation "h₄" => (by decide : 2 ≤ 4)

open Graft
variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
    {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
    {r : ℕ} [NeZero r]

theorem central_expansion {m : ℕ} (hm : 2 ≤ m) {i : (pieces C T m).index}
    (hi : hits C T m (tally p) i) (d : Arrangement (cut C T m i) m r) (x : Labelled m r) :
    pack ((centralSlice hm hi d.parameters).lift x) = d.total (pack x) := by
  have e := cut_lt C T m i hi.1 m (m+1) (by omega) le_rfl
  rw [cut_last,hit_length m hi] at e
  exact d.value_complete hm (centralCuts hi) x (cut_zero C T m i)
    (by rw [cut_last,hit_length m hi]; omega)

variable {i : (pieces C T 4).index} (hi : hits C T 4 (tally p) i)
local notation "M₃" => RibbonOperators.merge C T i
local notation "H" => merge_hits C T i hi

include hi in
theorem adjacency (b : Fin 4) :
    Adjacent (cut C T 4 i) (cut C T 3 (M₃ b.castSucc)) 3 b.val := by
  have ne : b.castSucc.val ≠ 4 := by simpa only [Fin.val_castSucc] using b.isLt.ne
  refine ⟨by omega,cut_zero _ _ _ _,fun j h => cut_lt C T 4 i hi.1 _ _ (by omega) (by omega),?_⟩
  intro j hj
  rw [RibbonOperators.merge,ite_eq_right ne]
  exact cut_adj C T 3 i b.val (by omega) j hj

def adjusted (d : Arrangement (cut C T 4 i) 4 r) (b : Fin 4) :
    Arrangement (cut C T 3 (M₃ b.castSucc)) 3 r :=
  (adjacency hi b).merge d

theorem side_branch (b : Fin 4) (x : Labelled 3 r) :
    pack ((side r b.castSucc).lift x) = if b.val < 3 then (pack x).joinAt b.val (fork r)
                                        else (fork r).joinAt 0 (pack x) := by
  have out (a : ℕ) (ha : a < 3) :
      pack ((rise r a ha).lift x) = (pack x).joinAt a (fork r) :=
    (join_eq (Join.mk (t:=3) (s:=2) (n:=4) (by decide) ha (by decide)) x (spheres r).point).symm
  fin_cases b
  · exact out 0 (by decide)
  · exact out 1 (by decide)
  · exact out 2 (by decide)
  · exact (join_eq (Join.mk (t:=2) (s:=3) (n:=4) (a:=0)
      (by decide) (by decide) (by decide)) (spheres r).point x).symm

theorem same_markings (d : Arrangement (cut C T 4 i) 4 r) (b : Fin 4) (x : Labelled 3 r) :
    (centralSlice h₃ (H b.castSucc) (adjusted hi d b).parameters).lift x =
      (centralSlice h₄ hi d.parameters).lift ((side r b.castSucc).lift x) := by
  apply pack_inj
  rw [central_expansion,central_expansion,side_branch]
  unfold adjusted
  split
  · exact (adjacency hi b).total_pair d (pack x) rfl ‹_›
  · exact (adjacency hi b).total_last d (pack x) rfl (by decide) (by omega)

theorem same_slice (d : Arrangement (cut C T 4 i) 4 r) (b : Fin 4) :
    centralSlice h₃ (H b.castSucc) (adjusted hi d b).parameters =
      refined hi (centralSlice h₄ hi d.parameters) b := by
  apply slice_eq
  intro x
  exact (same_markings hi d b x).trans (by
    have e {n m : ℕ} {hm : 2 ≤ m} {hn : 2 ≤ n} {f g : Twisted m r →* Twisted n r}
        (F : Slice hm hn f) (h : f = g) : (F.change h).lift = F.lift := by subst g; rfl
    rw [refined,e]
    rfl)

end LeanK6.Divisibility.RootForms.Refinement
end
