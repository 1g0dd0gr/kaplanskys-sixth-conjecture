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

public import LeanK6.Moduli.RootStacks.Ratios.Trees
public import LeanK6.Moduli.RootStacks.Equations.Sieve
public import LeanK6.Moduli.RootStacks.Equations.TransportSheaf
public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleRoot

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter


open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}


namespace Data

section
variable {R A : Type} [CommRing R] [CommRing A] (d : Data m R)

def minor (C : Tree m) : R :=
  ∏ a : Conditions C, d.den a.val.1 a.val.2.1 a.val.2.2

theorem minor_unit (C : Tree m) : IsUnit (d.minor C) ↔ d.Fits C := by
  rw [minor,IsUnit.prod_iff]
  exact ⟨fun h i j ne k hk => h ⟨(i,k,j),ne,hk⟩ (mem_univ _),
    fun h a _ => h _ _ a.property.1 _ a.property.2⟩

theorem minor_push (C : Tree m) (f : R →+* A) :
    (d.push f).minor C = f (d.minor C) := by
  rw [minor,minor,map_prod]
  rfl

theorem not_mem (p : Ideal R) [p.IsPrime] :
    ∃ a : TreeIndex m, d.minor (tree a) ∉ p := by
  let K := FractionRing (R ⧸ p)
  let f : R →+* K := (algebraMap (R ⧸ p) K).comp (Ideal.Quotient.mk p)
  obtain ⟨a,g⟩ := Field.exists_fits (d.push f)
  have e := ((d.push f).minor_unit _).mpr g
  rw [minor_push] at e
  refine ⟨a,fun h => e.ne_zero ?_⟩
  rw [show f = _ from rfl,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem.mpr h,map_zero]

end

def sieve (d : Data m S.unop) : Sieve S where
  arrows := fun {_} f => ∃ a : TreeIndex m, (d.push f.unop.hom.toRingHom).Fits (tree a)
  downward_closed := by
    rintro T U f ⟨a,h⟩ g
    exact ⟨a,h.push g.unop.hom.toRingHom⟩

theorem jointly (d : Data m S.unop) : JointlyEtale (sieve (S:=S) d) := by
  intro p hp
  obtain ⟨a,ha⟩ := d.not_mem p
  obtain ⟨B,_,_,f,hf,he,q,hq,k⟩ := Gather.basic_open _ p hp ha
  refine ⟨op (CommAlgCat.of ℂ B),(CommAlgCat.ofHom f).op,⟨a,?_⟩,he,q,hq,k⟩
  apply ((d.push f.toRingHom).minor_unit _).mp
  rw [minor_push]
  exact hf

theorem covering (d : Data m S.unop) : sieve (S:=S) d ∈ etaleTopology S :=
  covers_etale _ _ (jointly d)

theorem from_cover {d e : Data m S.unop} {P : Sieve S} (h : P ∈ etaleTopology S)
    (g : ∀ {T : Site} (f : T ⟶ S), P f →
      (d.push f.unop.hom.toRingHom).Rel (e.push f.unop.hom.toRingHom)) :
    d.Rel e := by
  intro i k j
  apply Frame.Transport.unique_scalar h
  intro T f hf
  rw [map_mul,map_mul]
  exact g f hf i k j

end Data

end LeanK6.Divisibility.RootAlgebra.Ratios
end
