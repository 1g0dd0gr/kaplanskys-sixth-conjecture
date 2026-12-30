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

public import LeanK6.Rigidity.Pentagon.Arrangement

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Refinement.Graft

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open scoped unitInterval Classical

variable {m r : ℕ} [NeZero r]

open Orbifold Slots
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

variable {β β' : ℕ → ℕ} {n n' s a t : ℕ}
  {D : Type} [Groupoid.{0} D] {hm : 2 ≤ m} {hn : 2 ≤ n} {hn' : 2 ≤ n'}
  {f : Twisted m r →* Twisted n r}

def value (U : Gluing D hm hn f) (d : D) (x : Labelled m r) : Branch r :=
  pack ((U.slice d).lift x)

theorem value_change (U : Gluing D hm hn f) {g : Twisted m r →* Twisted n r}
    (e : f = g) (d : D) (x : Labelled m r) : value (U.change e) d x = value U d x := by
  subst g
  rfl

theorem value_resize {h : Cuts β m n} {h' : Cuts β' m n'} (U : Gluing D hm hn (band r h))
    (e : n = n') (w : ∀ a, a ≤ m → β a = β' a) (d : D) (x : Labelled m r) :
    value (resize (h':=h') (hn':=hn') U e w) d x = value U d x := by
  subst n'
  unfold resize
  rw [value_change]

theorem value_outer (U : Gluing D hm hn f) (J : Join n s t a) (hs : 2 ≤ s) (ht : 2 ≤ t)
    (P : D ⥤ (rootAtlas s r).Orb) (d : D) (x : Labelled m r) :
    value (U.outer J hs ht P) d x =
      (value U d x).joinAt a (pack (Gluing.representative (P.obj d))) := by
  unfold Gluing.outer
  rw [value_change]
  exact (join_eq J ((U.slice d).lift x) (Gluing.representative (P.obj d))).symm

theorem value_inner (U : Gluing D hm hn f) (J : Join s n t a) (hs : 2 ≤ s) (ht : 2 ≤ t)
    (P : D ⥤ (rootAtlas s r).Orb) (d : D) (x : Labelled m r) :
    value (U.inner J hs ht P) d x =
      (pack (Gluing.representative (P.obj d))).joinAt a (value U d x) := by
  unfold Gluing.inner
  rw [value_change]
  exact (join_eq J (Gluing.representative (P.obj d)) ((U.slice d).lift x)).symm

namespace Arrangement
variable (d : Arrangement β m r) (hm : 2 ≤ m) (h : Cuts β m n) (x : Labelled m r)

theorem factor_value (i : ℕ) (hi : i ≤ m) (hs : 2 ≤ size β i) :
    pack (Gluing.representative ((factor β m r i hi hs).obj d.parameters)) = d.branch i :=
  d.represented hi hs

theorem value_extend (i : ℕ) (hi : i < m) (U : Partial r hm h i hi.le) :
    value (extend r hm h i hi U) d.parameters x =
      (value U d.parameters x).joinAt (β i) (d.branch i) := by
  unfold extend
  split
  · rw [value_change,value_outer,factor_value]
  · rename_i hs
    have v : size β i = 1 := by
      have := h.mono i (i+1) (by omega) hi
      unfold size at *
      omega
    have e := (d.ordered i hi.le).unary ((d.sizes i hi.le).trans v)
    rw [value_resize,e,Branch.join_leaf]
    change β i < expand β i m
    rw [expand,ite_eq_right (Nat.not_le_of_lt hi)]
    omega

theorem value_prefix (hz : β 0 = 0) (i : ℕ) (hi : i ≤ m) :
    value (prefixFamily r hm h hz i hi) d.parameters x = d.expandTo (pack x) i := by
  induction i with
  | zero =>
    rw [prefixFamily,value_resize,value_change]
    rfl
  | succ j ih =>
    rw [prefixFamily,d.value_extend,ih,expandTo]

theorem value_complete (hz : β 0 = 0) (last : β (m+1) = n+1) :
    value (complete r hm h hz last) d.parameters x = d.total (pack x) := by
  have c := d.value_prefix hm h x hz m le_rfl
  unfold complete
  split
  · rw [value_change,value_inner,factor_value,c]
    rfl
  · rename_i hs
    have v : size β m = 1 := by
      have := h.last
      unfold size at *
      omega
    have e := (d.ordered m le_rfl).unary ((d.sizes m le_rfl).trans v)
    rw [value_resize,total,e,← c,Branch.leaf_join]
    exact le_trans (by decide : 1 ≤ 2) (hm.trans (increasing h m le_rfl).size)

end Arrangement

end LeanK6.Divisibility.RootForms.Refinement.Graft
end
