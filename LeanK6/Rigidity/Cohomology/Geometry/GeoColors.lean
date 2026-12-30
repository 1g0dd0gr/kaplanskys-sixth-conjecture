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

public import LeanK6.Rigidity.Cohomology.Geometry.GeoSubgroup
public import LeanK6.ColoredSpheres.RibbonOperators.Color

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
The word stabilizer from the Hopf-algebra calculation agrees with the pullback of the
Young subgroup under strand permutation.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open LeanK6.ColoredSpheres.Braid DiskBraids
variable {m : ℕ} {α β : Type*}

theorem permutation_apply_inv (g : Equiv.Perm α) (x : α) : g (g⁻¹ x) = x :=
  g.apply_symm_apply x

theorem exchange_map (f : α → β) (i : ℕ) (p : List α) :
    exchange i (p.map f) = (exchange i p).map f := by
  induction i generalizing p with
  | zero => match p with | [] | [_] | _::_::_ => rfl
  | succ i ih =>
    cases p with
    | nil => rfl
    | cons x p => exact congrArg (f x :: ·) (ih p)

theorem shuffle_map (f : α → β) (g : Disk m) (p : List α) :
    shuffle m g (p.map f) = (shuffle m g p).map f := by
  induction g using disk_induction generalizing p with
  | one => rw [map_one,map_one]; rfl
  | atom i =>
    rw [shuffle_gen,shuffle_gen,switch_apply,switch_apply,List.length_map]
    split
    · exact exchange_map f i p
    · rfl
  | inv g ih =>
    rw [map_inv,map_inv]
    apply (shuffle m g).injective
    rw [permutation_apply_inv,ih,permutation_apply_inv]
  | mul g h ih ik =>
    rw [map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ik,ih]

def strand (g : Disk m) (i : Fin m) : Fin m :=
  (shuffle m g⁻¹ (List.finRange m)).get (Fin.cast (by rw [shuffle_length,List.length_finRange]) i)

theorem strand_list (g : Disk m) :
    List.ofFn (strand g) = shuffle m g⁻¹ (List.finRange m) := by
  apply List.ext_get (by rw [List.length_ofFn,shuffle_length,List.length_finRange])
  intro i hi hj
  rw [List.get_ofFn]
  rfl

theorem strand_pull (g : Disk m) (f : Fin m → α) :
    shuffle m g⁻¹ (List.ofFn f) = List.ofFn (f ∘ strand g) := by
  rw [← List.map_ofFn,strand_list,← shuffle_map,List.ofFn_eq_map]

theorem strand_mul (g h : Disk m) : strand (g*h) = strand g ∘ strand h := by
  apply List.ofFn_injective
  rw [strand_list,mul_inv_rev,map_mul,Equiv.Perm.mul_apply,← strand_list,strand_pull]

theorem strand_one (m : ℕ) : strand (1 : Disk m) = id := by
  apply List.ofFn_injective
  rw [strand_list,inv_one,map_one,List.ofFn_id]
  rfl

def positions (m : ℕ) : Disk m →* Perm m where
  toFun g :=
    { toFun := strand g
      invFun := strand g⁻¹
      left_inv := fun i => congrFun (by rw [← strand_mul,inv_mul_cancel,strand_one] :
        strand g⁻¹ ∘ strand g = id) i
      right_inv := fun i => congrFun (by rw [← strand_mul,mul_inv_cancel,strand_one] :
        strand g ∘ strand g⁻¹ = id) i }
  map_one' := Equiv.Perm.ext (fun i => congrFun (strand_one m) i)
  map_mul' g h := Equiv.Perm.ext (fun i => congrFun (strand_mul g h) i)

def young (κ : Fin m → α) : Subgroup (Perm m) where
  carrier := {g | κ ∘ g = κ}
  one_mem' := rfl
  mul_mem' := by
    intro g h hg hh
    exact (congrArg (fun f => f ∘ h) (show κ ∘ g = κ from hg)).trans hh
  inv_mem' := by
    intro g hg
    funext i
    exact (congrFun (show κ ∘ g = κ from hg) (g⁻¹ i)).symm.trans
      (congrArg κ (g.apply_symm_apply i))

theorem colors (p : List α) :
    colored p = (young p.get).comap (positions p.length) := by
  ext g
  have h : shuffle p.length g⁻¹ p = List.ofFn (p.get ∘ strand g) := by
    simpa only [List.ofFn_get] using strand_pull g p.get
  change shuffle p.length g p = p ↔ p.get ∘ strand g = p.get
  rw [← List.ofFn_inj,← h,List.ofFn_get,map_inv]
  constructor
  · intro eq
    apply (shuffle p.length g).injective
    rw [permutation_apply_inv,eq]
  · intro eq
    calc
      _ = shuffle p.length g ((shuffle p.length g)⁻¹ p) := congrArg _ eq.symm
      _ = p := permutation_apply_inv _ _

end LeanK6.PeriodMaps.Sphere.Geo
