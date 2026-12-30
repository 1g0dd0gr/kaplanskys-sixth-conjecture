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

public import LeanK6.Rigidity.Pentagon.Grafting
public import LeanK6.Rigidity.Pentagon.Specialize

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

structure Arrangement (β : ℕ → ℕ) (m r : ℕ) [NeZero r] where
  branch : ℕ → Branch r
  sizes : ∀ i, i ≤ m → (branch i).count = size β i
  ordered : ∀ i, i ≤ m → (branch i).Ordered

variable {β : ℕ → ℕ}

namespace Branch

def put (x : Branch r) (h : x.count = m) : Labelled m r :=
  h ▸ x.label

theorem put_pack (x : Branch r) (h : x.count = m) : pack (x.put h) = x := by
  subst m
  rfl

theorem put_lifted {x : Branch r} (hx : x.Ordered) (h : x.count = m) :
    Spheres.lifted (x.put h).proj = x.put h := by
  subst m
  exact hx.2

theorem put_chamber {x : Branch r} (hx : x.Ordered) (h : x.count = m) :
    (x.put h).proj ∈ chamber m r := by
  subst m
  exact hx.1

end Branch

namespace Arrangement

variable (d : Arrangement β m r)

def parameters : Parameters β m r := fun j =>
  rootPoint ((d.branch j.val.val).put (d.sizes j.val.val (Nat.le_of_lt_succ j.val.isLt))).proj

theorem represented {i : ℕ} (hi : i ≤ m) (hs : 2 ≤ size β i) :
    pack (Gluing.representative
      (d.parameters ⟨⟨i,Nat.lt_succ_of_le hi⟩,hs⟩)) = d.branch i := by
  change pack (Spheres.lifted ((d.branch i).put (d.sizes i hi)).proj) = d.branch i
  rw [Branch.put_lifted (d.ordered i hi),Branch.put_pack]

def standard (β : ℕ → ℕ) (m r : ℕ) [NeZero r] (t : I) : Arrangement β m r where
  branch i := pack (Inward.labels (size β i) r t)
  sizes _ _ := rfl
  ordered i _ := Branch.ordered_pack (Inward.sphere (size β i) r t).property

theorem standard_parameters (β : ℕ → ℕ) (m r : ℕ) [NeZero r] (t : I) :
    (standard β m r t).parameters = Inward.placement β m r t := rfl

def specialize (β : ℕ → ℕ) (m r : ℕ) [NeZero r] :
    (standard β m r 1).parameters ⟶ (standard β m r 0).parameters :=
  Inward.specialize β m r

def expandTo (x : Branch r) : ℕ → Branch r
  | 0 => x
  | i+1 => (expandTo x i).joinAt (β i) (d.branch i)

def total (x : Branch r) : Branch r := (d.branch m).joinAt 0 (d.expandTo x m)

end Arrangement

end LeanK6.Divisibility.RootForms.Refinement.Graft
end
