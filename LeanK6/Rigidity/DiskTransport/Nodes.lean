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

public import LeanK6.Rigidity.DiskTransport.Support
public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocTwistLabel
public import LeanK6.Rigidity.DiskTransport.Turn

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Slots

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli RootComparison.Etale.Gerbe

inductive Change (P : ℕ → ℕ → Prop) (n r : ℕ) [NeZero r] : Twisted n r → Prop
  | finite (i : Fin n) (hi : P i.val (i.val+1)) (z : Four.Root r) :
      Change P n r (atMark r (some i) z)
  | outer (hn : 0 < n) (h : P 0 n) (z : Four.Root r) :
      Change P n r (atMark r (none : Option (Fin n)) z)
  | smoothing {t s a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)] (K : Join t s n a)
      (h : P a (a+s)) (x : Reading t r) (y : Reading s r) (b : Reading n r)
      (δ ε : b.point ⟶ (sewn K x y).point) (same : fixedOutside K (inv δ ≫ ε)) :
      ∀ {A : Automorphisms (K.glue x.room.label y.room.label)},
        A.val = (b.encode (sewn K x y) δ).val⁻¹ * (b.encode (sewn K x y) ε).val →
        ∀ S : Collar.Sweep Fact.out A, Change P n r S.code

variable {P : ℕ → ℕ → Prop} {n r : ℕ} [NeZero r]

theorem Change.power {g : Twisted n r} (hg : Change P n r g) :
    ∃ a b, a < b ∧ b ≤ n ∧ P a b ∧ ∃ j : ℤ, g = geo r n a b ^ j := by
  cases hg with
  | finite i hi z =>
    obtain ⟨j,rfl⟩ := root_exists z
    refine ⟨_,_,Nat.lt_succ_self _,i.isLt,hi,j,?_⟩
    rw [map_zpow,atMark_finite]
  | outer hn h z =>
    obtain ⟨j,rfl⟩ := root_exists z
    refine ⟨0,n,hn,le_rfl,h,j,?_⟩
    rw [map_zpow,atMark_outer]
  | @smoothing t s a _ _ _ K h x y b δ ε same A d S =>
    obtain ⟨j,e⟩ := ambiguity_power K x y b δ ε same
    have := K.mark
    have := K.sum
    have := K.one
    refine ⟨a,a+s,by omega,by omega,h,j,?_⟩
    rw [S.code_eq,d,e,inv_mul_cancel_left]

theorem Change.node {t s a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
    (K : Join t s n a) (h : P a (a+s)) (x : Reading t r) (y : Reading s r) (b : Reading n r)
    (δ ε : b.point ⟶ (sewn K x y).point) (same : fixedOutside K (inv δ ≫ ε)) :
    Change P n r ((b.encode (sewn K x y) δ).val⁻¹ * (b.encode (sewn K x y) ε).val) := by
  obtain ⟨z,e,_⟩ := ambiguity K (X:=x.point) (Y:=y.point) δ ε same
  obtain ⟨ζ,rfl⟩ := (angle r).surjective z
  obtain ⟨j,rfl⟩ := root_exists ζ
  have u := Reading.encode_comp (b:=b) (c:=sewn K x y) (d:=sewn K x y) δ
    (RootComparison.Etale.Gerbe.twist K x.point y.point (angle r (Multiplicative.ofAdd 1 ^ j)))
  rw [e,twist_code] at u
  have d : (Collar.branchTurn K x.room.label y.room.label (Multiplicative.ofAdd 1 ^ j)).val =
      (b.encode (sewn K x y) δ).val⁻¹ * (b.encode (sewn K x y) ε).val := by
    rw [u,inv_mul_cancel_left]
    rfl
  have v := Change.smoothing K h x y b δ ε same d (Collar.swept K x.room.label y.room.label j)
  rwa [Collar.Sweep.code_eq,d] at v

theorem change_node {t s a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
    (K : Join t s n a) (h : P a (a+s)) :
    Change P n r (geo r n a (a+s)) := by
  let get (m : ℕ) [Fact (2 ≤ m)] : Reading m r :=
    label (Spheres.lifted (chamber_connected (m:=m) (r:=r)).nonempty.some)
  let x := get t
  let y := get s
  let b := sewn K x y
  let z : Four.Root r := Multiplicative.ofAdd 1
  let v := RootComparison.Etale.Gerbe.twist K x.point y.point (angle r z)
  have f : fixedOutside K (inv (𝟙 b.point) ≫ v) := by
    simp only [IsIso.inv_id,Category.id_comp]
    intro k hk
    rw [value_twist,ite_eq_right hk]
  have d : (Collar.branchTurn K x.room.label y.room.label (Multiplicative.ofAdd 1 ^ (1:ℤ))).val =
      (b.encode b (𝟙 _)).val⁻¹ * (b.encode b v).val := by
    unfold b v
    rw [zpow_one,Reading.encode_id,inv_one,one_mul,twist_code]
    rfl
  have e := Change.smoothing K h x y b (𝟙 _) v f d (Collar.swept K x.room.label y.room.label 1)
  rwa [Collar.turn_action,zpow_one] at e

theorem change_geo {a b : ℕ} (hab : a < b) (hb : b ≤ n) (h : P a b) :
    Change P n r (geo r n a b) := by
  by_cases e : b = a+1
  · subst b
    rw [← atMark_finite (r:=r) (i:=⟨a,hb⟩)]
    exact Change.finite _ h _
  by_cases f : a = 0 ∧ b = n
  · obtain ⟨rfl,rfl⟩ := f
    rw [← atMark_outer]
    exact Change.outer hab h _
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hab.le
  let t := n + 1 - s
  let : Fact (2 ≤ n) := ⟨by omega⟩
  let : Fact (2 ≤ s) := ⟨by omega⟩
  let : Fact (2 ≤ t) := ⟨by omega⟩
  exact change_node (t:=t) ⟨by omega,by omega,by omega⟩ h

theorem supported_changes : Supported P n r ≤ Subgroup.closure {g | Change P n r g} := by
  rw [Supported,Subgroup.closure_le]
  rintro _ ⟨a,b,hab,hb,h,rfl⟩
  exact Subgroup.subset_closure (change_geo hab hb h)

theorem changes_generate : Supported P n r = Subgroup.closure {g | Change P n r g} := by
  refine le_antisymm supported_changes ?_
  rw [Subgroup.closure_le]
  intro g hg
  obtain ⟨a,b,hab,hb,p,j,rfl⟩ := Change.power hg
  exact Subgroup.zpow_mem _ (supported_geo hab hb p) j

end LeanK6.Divisibility.RootForms.Slots
end
