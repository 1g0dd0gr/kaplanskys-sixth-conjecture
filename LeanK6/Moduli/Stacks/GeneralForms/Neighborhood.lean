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

public import LeanK6.Moduli.Stacks.GeneralForms.Detection

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open LeanK6.PeriodMaps.Harmonic.Elliptic
open ClosedHermitianForm (coords)
open Topology Filter Metric Set
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal

namespace LeanK6.Divisibility.GeneralForms

variable {A B D : Orbifold.Atlas}

structure Neighborhood (A : Orbifold.Atlas) where
  V : Type
  [normed : NormedAddCommGroup V]
  [space : NormedSpace ℝ V]
  ξ : C(V,A.Obj)
  U : Set V
  opens : IsOpen U
  convex : Convex ℝ U
  O : Set A.Obj
  opened : IsOpen O
  lift : A.Obj → V
  continuous : ContinuousOn lift O
  inside : MapsTo lift O U
  arrow : ∀ x ∈ O, x ⟶ ξ (lift x)
  family : Continuous (fun x : O => (⟨x.val,ξ (lift x),arrow x x.property⟩ : Orbifold.Arrow A.Obj))

attribute [instance] Neighborhood.normed Neighborhood.space

namespace Neighborhood

variable (P : Neighborhood A) (E : LocalSystem A.Orb) (b : E.Z)

abbrev plot : Plot A.Orb P.V := chart P.ξ

def Regular (P : Neighborhood A) (E : LocalSystem A.Orb) (b : E.Z) :=
  ∀ x ∈ P.U, P.plot.RegularAt E b x

def ZeroForm (P : Neighborhood A) (E : LocalSystem A.Orb) (b : E.Z) :=
  ∀ x ∈ P.U, ∀ v, P.plot.form E b x v = 0

theorem square {x y : A.Obj} (p : Path x y) (hp : ∀ t, p t ∈ P.O) (hx : x ∈ P.O) (hy : y ∈ P.O) :
    A.segment ⟦p⟧ ≫ A.jump (P.arrow y hy) =
      A.jump (P.arrow x hx) ≫ P.plot.edge (P.lift x) (P.lift y) := by
  let q : Path (⟨x,hx⟩ : P.O) ⟨y,hy⟩ :=
    ⟨⟨fun t => ⟨p t,hp t⟩,p.continuous.subtype_mk _⟩,Subtype.ext p.source,Subtype.ext p.target⟩
  let r := p.map' (P.continuous.mono (Set.range_subset_iff.mpr hp))
  unfold plot
  rw [chart_edge P.ξ r]
  exact A.square (q.map P.family)

theorem zero_segment (n : Normalized E b) (h : P.Regular E b) (hz : P.ZeroForm E b)
    {x y : A.Obj} (p : Path x y) (hp : ∀ t, p t ∈ P.O) :
    b.val _ _ (A.segment ⟦p⟧) = 0 := by
  have hx : x ∈ P.O := p.source ▸ hp 0
  have hy : y ∈ P.O := p.target ▸ hp 1
  have e := congrArg (b.val _ _) (P.square p hp hx hy)
  have eq := potential_zero_on E b P.plot P.opens P.convex h hz (P.inside hx) (P.inside hy)
  unfold Plot.potential at eq
  erw [b.property,b.property,n,n,eq,map_zero (E.T _),map_zero (E.T _),add_zero,zero_add] at e
  exact e

theorem zero_regular : P.Regular E 0 :=
  fun _ _ => regular_zero _

theorem zero : P.ZeroForm E 0 :=
  fun _ _ v => derivative_const 0 _ v

end Neighborhood

variable {I : Type*} (P : I → Neighborhood A)
    (cover : ∀ x : A.Obj, ∃ i, x ∈ (P i).O)
    (E : LocalSystem A.Orb) (b : E.Z)

include cover in
theorem forms_detect (n : Normalized E b) (hr : ∀ i, (P i).Regular E b) :
    (∀ i, (P i).ZeroForm E b) ↔ b = 0 := by
  constructor
  · intro h
    apply local_to_global E b _ n
    intro x
    obtain ⟨i,hi⟩ := cover x
    exact ⟨(P i).O,(P i).opened.mem_nhds hi,fun _ p hp =>
      (P i).zero_segment E b n (hr i) (h i) p hp⟩
  · rintro rfl i
    exact (P i).zero E

include cover in
theorem canonical_zero (a : Representatives A.Orb) (ss : E.Semisimple) (c : E.H)
    (n : Normalized E (a.lift E ss c)) (hr : ∀ i, (P i).Regular E (a.lift E ss c)) :
    (∀ i, (P i).ZeroForm E (a.lift E ss c)) ↔ c = 0 := by
  rw [forms_detect P cover E _ n hr]
  constructor
  · intro e
    rw [← a.represents E ss c,e,map_zero]
  · rintro rfl
    exact map_zero _

include cover in
theorem pull_zero_iff (L : LocalSystem B.Orb) (tt : L.Semisimple) (z : L.H)
    {a : Representatives A.Orb} {k : Representatives B.Orb} (F : A.Map B)
    (hf : a.Admissible k F.induced) (n : Normalized L (k.lift L tt z))
    (hr : ∀ i, (P i).Regular (L.pull F.induced) (L.pullZ F.induced (k.lift L tt z))) :
    (∀ i, (P i).ZeroForm (L.pull F.induced) (L.pullZ F.induced (k.lift L tt z))) ↔
    L.pullH F.induced z = 0 := by
  have m : Normalized (L.pull F.induced) (L.pullZ F.induced (k.lift L tt z)) :=
    Normalized.pull F L _ n
  rw [← hf.pull L tt z] at m hr ⊢
  exact canonical_zero P cover _ a _ _ m hr


end LeanK6.Divisibility.GeneralForms
end
