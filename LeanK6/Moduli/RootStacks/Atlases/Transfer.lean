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

public import LeanK6.Moduli.RootStacks.Atlases.Local

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.RootSpace
open CategoryTheory LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical unitInterval
open LeanK6.PeriodMaps.Spheres LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli Moduli.RootCurve
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5400
variable {m r : ℕ} [NeZero r] [Fact (2 ≤ m)]

namespace Room
variable {x y z : Room m r}
local notation "hm" => (Fact.out : 2 ≤ m)

abbrev From (x y : Room m r) := {g : Twisted m r // g • y.label = x.label}

theorem projects (g : From x y) : rotate (turns m r g.val) y.label.proj = x.label.proj :=
  (rotate_turns g.val y.label).trans (congrArg Bundle.TotalSpace.proj g.property)

def exchange (g : From x y) : standard x.mem ⟶ standard y.mem :=
  lift hm x.mem y.mem _ (projects g)

theorem exchange_bijective (x y : Room m r) : Function.Bijective (exchange (x:=x) (y:=y)) := by
  constructor
  · intro g t eq
    exact Subtype.ext (Moduli.lift_unique (RootCurve.lift_unique hm x.mem y.mem
      (projects g) (projects t) eq) (g.property.trans t.property.symm))
  · intro a
    obtain ⟨g,e,k⟩ := lift_surjective hm x.mem y.mem a
    obtain ⟨t,⟨ht,h⟩,_⟩ := lift_arrow y.label x.label g e
    subst g
    exact ⟨⟨t,h⟩,k⟩

def one (x : Room m r) : From x x := ⟨1,one_smul _ _⟩

def seq (g : From x y) (t : From y z) : From x z :=
  ⟨g.val*t.val,by rw [mul_smul,t.property,g.property]⟩

theorem exchange_one (x : Room m r) : exchange (one x) = 𝟙 _ := by
  have a : turns m r (one x).val = 1 := map_one _
  exact (congrArg (fun f : {g : Gauge m r // rotate g x.label.proj = x.label.proj} =>
    lift hm x.mem x.mem f.val f.property)
    (show (⟨_,projects (one x)⟩ : {g : Gauge m r // rotate g x.label.proj = x.label.proj}) =
      ⟨1,rotate_one _⟩ from Subtype.ext a)).trans (lift_id hm x.mem)

theorem exchange_seq (g : From x y) (t : From y z) :
    exchange g ≫ exchange t = exchange (seq g t) := by
  have e : turns m r (seq g t).val = turns m r g.val * turns m r t.val := map_mul _ _ _
  have d : rotate (turns m r g.val * turns m r t.val) z.label.proj = x.label.proj := by
    rw [← e];exact projects (seq g t)
  exact (lift_comp hm x.mem y.mem z.mem (projects g) (projects t) d).trans
    (congrArg (fun f : {g : Gauge m r // rotate g z.label.proj = x.label.proj} =>
      lift hm x.mem z.mem f.val f.property)
      (show (⟨_,d⟩ : {g : Gauge m r // rotate g z.label.proj = x.label.proj}) =
        ⟨_,projects (seq g t)⟩ from Subtype.ext e.symm))

def transfer (g : From x y) : x.base ⟶ y.base :=
  Groupoid.inv x.iso ≫ exchange g ≫ y.iso

def decode (x y : Room m r) : From x y ≃ (x.base ⟶ y.base) where
  toFun := transfer
  invFun a := (Equiv.ofBijective _ (exchange_bijective x y)).symm (x.iso ≫ a ≫ Groupoid.inv y.iso)
  left_inv g := by
    simp only [transfer,Category.assoc,Groupoid.inv_eq_inv,IsIso.hom_inv_id,
      Category.comp_id,IsIso.hom_inv_id_assoc]
    exact (Equiv.ofBijective _ (exchange_bijective x y)).symm_apply_apply g
  right_inv a := by
    let e := Equiv.ofBijective _ (exchange_bijective x y)
    change Groupoid.inv x.iso ≫ e (e.symm _) ≫ y.iso = a
    simp only [e.apply_symm_apply,Category.assoc,Groupoid.inv_eq_inv,IsIso.inv_hom_id,
      IsIso.inv_hom_id_assoc,Category.comp_id]

def code (x y : Room m r) := (decode x y).symm

theorem code_one (x : Room m r) : (code x x (𝟙 _)).val = 1 := by
  suffices h : code x x (𝟙 _) = one x from congrArg Subtype.val h
  apply (decode x x).injective
  rw [code,Equiv.apply_symm_apply]
  change _ = transfer _
  rw [transfer,exchange_one,Category.id_comp,Groupoid.inv_comp]

theorem code_mul (a : x.base ⟶ y.base) (b : y.base ⟶ z.base) :
    (code x z (a ≫ b)).val = (code x y a).val * (code y z b).val := by
  obtain ⟨g,rfl⟩ := (decode x y).surjective a
  obtain ⟨t,rfl⟩ := (decode y z).surjective b
  have e : decode x y g ≫ decode y z t = decode x z (seq g t) := by
    change transfer g ≫ transfer t = transfer (seq g t)
    simp only [transfer,← exchange_seq,Category.assoc,Groupoid.inv_eq_inv,IsIso.hom_inv_id_assoc]
  rw [e,code,code,code,Equiv.symm_apply_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

end Room

end LeanK6.Divisibility.RootSpace
end

