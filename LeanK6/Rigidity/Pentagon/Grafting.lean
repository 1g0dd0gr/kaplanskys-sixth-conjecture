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

public import LeanK6.Rigidity.Pentagon.Units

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

structure Branch (r : ℕ) [NeZero r] where
  count : ℕ
  label : Labelled count r

def pack (x : Labelled m r) : Branch r := ⟨m,x⟩

theorem pack_inj {x y : Labelled m r} (e : pack x = pack y) : x = y := by
  cases e
  rfl

def leaf (r : ℕ) [NeZero r] : Branch r := pack (unit r)

def fork (r : ℕ) [NeZero r] : Branch r := pack (Spheres.lifted (pair r))

variable {t s u n a b : ℕ}

def Branch.joinAt (x : Branch r) (a : ℕ) (y : Branch r) : Branch r :=
  if h : a < x.count ∧ 1 ≤ y.count then
    let J : Join x.count y.count (x.count+y.count-1) a := ⟨by omega,h.1,h.2⟩
    pack (J.glue x.label y.label)
  else x

theorem join_eq (J : Join t s n a) (x : Labelled t r) (y : Labelled s r) :
    (pack x).joinAt a (pack y) = pack (J.glue x y) := by
  have en : n = t+s-1 := by have := J.sum; omega
  subst n
  rw [Branch.joinAt,dite_eq_left ⟨J.mark,J.one⟩]
  rfl

namespace Branch

variable {x y z : Branch r}

theorem count_join (ha : a < x.count) (hy : 1 ≤ y.count) :
    (x.joinAt a y).count = x.count + y.count - 1 := by
  rw [joinAt,dite_eq_left ⟨ha,hy⟩]
  rfl

theorem join_leaf (ha : a < x.count) : x.joinAt a (leaf r) = x := by
  let J : Join x.count 1 x.count a := ⟨rfl,ha,le_rfl⟩
  exact (join_eq J x.label (unit r)).trans (congrArg pack (glue_right J x.label))

theorem leaf_join (hx : 1 ≤ x.count) : (leaf r).joinAt 0 x = x := by
  let J : Join 1 x.count x.count 0 := ⟨by omega,by decide,hx⟩
  exact (join_eq J (unit r) x.label).trans (congrArg pack (glue_left J x.label))

theorem nested (ha : a < x.count) (hb : b < y.count) (hz : 1 ≤ z.count) :
    x.joinAt a (y.joinAt b z) = (x.joinAt a y).joinAt (a+b) z := by
  let A : Join x.count y.count (x.count + y.count - 1) a := ⟨by omega,ha,by omega⟩
  let B : Join (x.count + y.count - 1) z.count (x.count+y.count+z.count-2) (a+b) :=
    ⟨by omega,by omega,hz⟩
  let C : Join y.count z.count (y.count+z.count-1) b := ⟨by omega,hb,hz⟩
  let D : Join x.count (y.count+z.count-1) (x.count+y.count+z.count-2) a :=
    ⟨by omega,ha,by omega⟩
  rw [show x = pack x.label from rfl,show y = pack y.label from rfl,show z = pack z.label from rfl,
    join_eq C,join_eq D,join_eq A,join_eq B]
  exact congrArg pack (Join.glue_nested A B C D _ _ _)

theorem disjoint (hab : a < b) (hb : b < x.count) (hy : 1 ≤ y.count) (hz : 1 ≤ z.count)
    {c : ℕ} (hc : c+1 = b+z.count) :
    (x.joinAt b y).joinAt a z = (x.joinAt a z).joinAt c y := by
  let A : Join x.count y.count (x.count + y.count - 1) b := ⟨by omega,hb,hy⟩
  let B : Join (x.count + y.count - 1) z.count (x.count+y.count+z.count-2) a :=
    ⟨by omega,by omega,hz⟩
  let C : Join x.count z.count (x.count+z.count-1) a := ⟨by omega,by omega,hz⟩
  let D : Join (x.count+z.count-1) y.count (x.count+y.count+z.count-2) c :=
    ⟨by omega,by omega,hy⟩
  rw [show x = pack x.label from rfl,show y = pack y.label from rfl,show z = pack z.label from rfl,
    join_eq A,join_eq B,join_eq C,join_eq D]
  exact congrArg pack (Join.glue_disjoint A B C D hab hc _ _ _)

def Ordered (p : Branch r) : Prop :=
  p.label.proj ∈ chamber p.count r ∧ Spheres.lifted p.label.proj = p.label

theorem ordered_pack {p : Stable m r} (h : p ∈ chamber m r) :
    (pack (Spheres.lifted p)).Ordered := by
  change (Spheres.lifted p).proj ∈ chamber m r ∧ Spheres.lifted (Spheres.lifted p).proj = _
  rw [lifted_proj]
  exact ⟨h,rfl⟩

theorem ordered_fork : (fork r).Ordered := ordered_pack pair_chamber

theorem Ordered.join (hx : x.Ordered) (hy : y.Ordered) (a : ℕ) :
    (x.joinAt a y).Ordered := by
  unfold joinAt
  split
  · rename_i h
    let J : Join x.count y.count (x.count + y.count - 1) a := ⟨by omega,h.1,h.2⟩
    change (pack (J.glue x.label y.label)).Ordered
    rw [← hx.2,← hy.2,J.glue_lifted hx.1 hy.1]
    exact ordered_pack (J.graft_chamber hx.1 hy.1)
  · exact hx

theorem Ordered.unary (hx : x.Ordered) (h : x.count = 1) : x = leaf r := by
  obtain ⟨m,y⟩ := x
  change m = 1 at h
  subst m
  have e : y.proj = Inward.vertex r 1 := by
    apply Subtype.ext
    funext i j k
    rw [Subsingleton.elim k i,stable_self,stable_self]
  exact congrArg pack ((show Spheres.lifted y.proj = y from hx.2).symm.trans
    (congrArg Spheres.lifted e))

end Branch

end LeanK6.Divisibility.RootForms.Refinement.Graft
end
