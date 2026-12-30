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

public import LeanK6.Moduli.RootStacks.Atlases.HolomorphicForms
public import LeanK6.Moduli.Stacks.LocalCharts.Factor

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

open Presentations GeneralForms
local notation "hm" => (Fact.out : 2 ≤ m)

def objectMap (x : (rootAtlas m r).Orb) := point (fromStable (rootValue x))

def jumped {x y : Stable m r} (g : Gauge m r) (e : rotate g y = x) :
    point (fromStable x) ⟶ point (fromStable y) :=
  jump (lift hm (around x) (around y) g e)

theorem jumped_eq {x y : Stable m r} (e : x = y) :
    jumped 1 ((rotate_one y).trans e.symm) =
    eqToHom (congrArg (fun x => point (fromStable x)) e) := by
  subst y
  rw [jumped,lift_id]
  exact (atlas m r).jump_id _

theorem jumped_map (p q : Labelled m r) (g : Gauge m r) (e : rotate g q.proj = p.proj) :
    (realize m r).map (modelEdge p q (root_paths hm p q (rootJump g e))) = jumped g e := by
  let k := root_paths hm p q (rootJump g e)
  obtain ⟨u,v⟩ := root_jump_lift hm p q g e
  refine (realize_lift k v).trans ?_
  exact congrArg (fun f : {g : Gauge m r // rotate g q.proj = p.proj} => jumped f.val f.property)
    (show (⟨turns m r k,(rotate_turns k q).trans (congrArg Bundle.TotalSpace.proj v)⟩ :
        {g : Gauge m r // rotate g q.proj = p.proj}) = ⟨g,e⟩ from Subtype.ext u)

theorem realize_id {p q : Labelled m r} (g : Twisted m r) (e : p.proj = q.proj)
    (k : (rootModel hm).map (modelEdge p q g) = eqToHom (congrArg rootPoint e)) :
    (realize m r).map (modelEdge p q g) = eqToHom (congrArg (fun x => point (fromStable x)) e) := by
  have h := jumped_map p q 1 ((rotate_one q.proj).trans e.symm)
  rw [root_jump_eq e,← k,root_model_map] at h
  exact h.trans (jumped_eq e)

def conversion : ResolutionMap.Lift (rootResolution hm) (realize m r) where
  obj := objectMap
  exact_obj _ := rfl
  equal p q g e k := by
    rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
    exact realize_id (p:=p.lift) (q:=q.lift) g (congrArg rootValue e) k

def toCurves : (rootAtlas m r).Orb ⥤ (atlas m r).Orb := conversion.descend

theorem to_object (x : Stable m r) :
    toCurves.obj (rootPoint x) = point (fromStable x) := rfl

theorem to_model (p q : Labelled m r) (g : Twisted m r) :
    toCurves.map ((rootModel hm).map (modelEdge p q g)) = (realize m r).map (modelEdge p q g) := by
  have h := conversion.square (modelEdge p q g)
  change _ = eqToHom rfl ≫ _ ≫ eqToHom rfl at h
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id] at h
  exact h.symm

theorem to_square : rootModel (r:=r) hm ⋙ toCurves = realize m r := conversion.factor.symm

theorem to_jump {x y : Stable m r} (g : Gauge m r) (e : rotate g y = x) :
    toCurves.map (rootJump g e) = jumped g e := by
  obtain ⟨p,rfl⟩ := labelled_surj x
  obtain ⟨q,rfl⟩ := labelled_surj y
  exact (congrArg toCurves.map (root_model_inv hm p q (rootJump g e))).symm.trans
    ((to_model p q _).trans (jumped_map p q g e))

instance to_equivalence : (toCurves (m:=m) (r:=r)).IsEquivalence where
  full := conversion.full
  faithful := conversion.faithful
  essSurj := by
    constructor
    intro a
    obtain ⟨p,⟨e⟩⟩ := reached a
    exact ⟨(rootModel hm).obj p,⟨asIso ((atlas m r).jump e)⟩⟩

def equivalence : (rootAtlas m r).Orb ≌ (atlas m r).Orb := toCurves.asEquivalence

theorem to_vertical {x y : (rootAtlas m r).Orb} {u : x ⟶ y} (h : Vertical u) :
    Vertical (toCurves.map u) := by
  obtain ⟨g,rfl⟩ := h
  exact ⟨_,to_jump g.val g.property⟩

end LeanK6.Divisibility.RootSpace
end

