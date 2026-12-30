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

public import LeanK6.Rigidity.DiskTransport.Sweep
public import LeanK6.Moduli.MarkedSpheres.Joint

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Collar

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Moduli Orbifold
open scoped unitInterval Classical

variable {m r : ℕ} [NeZero r]

open LeanK6.PeriodMaps.Sphere.Geo.Latitude Moduli.Grafted
variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
  (K : Join t s n a) (p : Labelled t r) (q : Labelled s r)
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)

def axis : (reconstruct (K.glue p q).proj).Node :=
  (reconstruct_graft K p q).inNode ht ((reconstruct q.proj).top hs)

def branchTurn (z : Four.Root r) : Automorphisms (K.glue p q) :=
  glueAutomorphisms K p q (markRotation ht p (some ⟨a,K.mark⟩) z,1)

theorem axis_scale (z : Four.Root r) (V : (reconstruct (K.glue p q).proj).Node) :
    (rootCharacters hn _ (branchTurn K p q z)).2 V =
      if V = axis K p q then angle r z else 1 := by
  let H := reconstruct_graft K p q
  have M := labelled_glue_roots K (p:=p) (q:=q) ht hs hn
    (markRotation ht p (some ⟨a,K.mark⟩) z) 1
  rw [characters_mark,map_one] at M
  by_cases e : V = axis K p q
  · rw [ite_eq_left e,e]
    exact M.seam.trans (by simp)
  rw [ite_eq_right e]
  rcases H.all_vertices V.val with ⟨U,h⟩ | ⟨U,h⟩
  · have v : U.val ≠ Finset.univ := by
      intro l
      apply V.property
      rw [h]
      change outerSet K U.val = _
      ext i
      simp [l]
    rw [show V = H.outNode ⟨U,v⟩ from Subtype.ext h]
    exact M.oldNode _
  have v : U.val ≠ Finset.univ := fun l => e (Subtype.ext
    (h.trans (congrArg H.inside (show U = (reconstruct q.proj).top hs from Subtype.ext l))))
  rw [show V = H.inNode ht U from Subtype.ext h]
  exact M.newNode ⟨U,v⟩

def counts (j : ℤ) (V : (reconstruct (K.glue p q).proj).Node) : ℤ :=
  if V = axis K p q then j else 0

theorem turn_indices (j : ℤ) :
    Indices (rootCharacters hn _ (branchTurn K p q (Multiplicative.ofAdd 1 ^ j)))
      (counts K p q j) := by
  intro V
  rw [axis_scale,counts]
  split
  · rw [map_zpow,angle_one]
    exact zpow_mul _ _ _
  · rw [mul_zero,zpow_zero]
    rfl

def swept (j : ℤ) : Sweep hn (branchTurn K p q (Multiplicative.ofAdd 1 ^ j)) :=
  Sweep.fromFrame (Framed.standard (turn_indices K p q j))

theorem wind (j : ℤ) (V : (reconstruct (K.glue p q).proj).Node) (u : I) :
    (reconstruct (K.glue p q).proj).normals (forget ((swept K p q j).square.rim u)) V =
      winding (counts K p q j V) u * (((swept K p q j).width:ℂ) ^ r) := by
  rw [Sweep.rim_normal]
  change (lift r (counts K p q j V) u * (swept K p q j).width) ^ r = _
  rw [mul_pow,lift_power]

theorem one_turn (u : I) :
    (reconstruct (K.glue p q).proj).normals (forget ((swept K p q 1).square.rim u))
      (axis K p q) = winding 1 u * (((swept K p q 1).width:ℂ) ^ r) := by
  rw [wind,counts,ite_eq_left rfl]

theorem turn_action (j : ℤ) :
    (swept K p q j).code = geo r n a (a+s) ^ j := by
  rw [Sweep.code_eq]
  change joint K r (atMark r (some ⟨a,K.mark⟩) _,1) = _
  rw [map_zpow,atMark_finite,clutchHom_mk,map_one,mul_one,map_zpow,
    clutch_node K.sum K.mark K.one,inner_geo K.sum K.mark K.one le_rfl,Nat.add_zero]

end LeanK6.Divisibility.RootForms.Collar
end
