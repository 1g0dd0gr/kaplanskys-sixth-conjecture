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

public import LeanK6.Moduli.MarkedSpheres.Trivalent
public import LeanK6.Moduli.MarkedSpheres.Vertices
public import LeanK6.Rigidity.DiskTransport.Smooth

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Strata
open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli Orbifold
open scoped Classical

variable {m r : ℕ} [NeZero r]
variable {s t n a : ℕ}

def freedom (p : Labelled m r) (k : ℕ) : Prop :=
  ∃ C : Tree m, project p.proj = C.coord ∧ Fintype.card C.Free = k

theorem rigid_iff (p : Labelled m r) : freedom p 0 ↔ Trivalent p := by
  constructor
  · rintro ⟨C,h,z⟩
    exact ⟨C,Fintype.card_eq_zero_iff.mp z,h⟩
  rintro ⟨C,t,h⟩
  let : IsEmpty C.Free := t
  exact ⟨C,h,Fintype.card_eq_zero⟩

theorem count (C : Tree m) (hm : 2 ≤ m) :
    Fintype.card C.Free + Fintype.card C.Vertex + 1 = m := by
  have e := C.dimension hm
  rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi] at e
  rw [Fintype.card_congr (C.split_root hm),Fintype.card_option]
  omega

theorem additive {C : Tree t} {D : Tree s} {G : Tree n} {J : Join t s n a}
    (h : Grafted J C D G) (ht : 2 ≤ t) (hs : 2 ≤ s) :
    Fintype.card G.Free = Fintype.card C.Free + Fintype.card D.Free := by
  have e := J.sum
  have c := count G (by omega)
  rw [← Fintype.card_congr h.components,Fintype.card_sum] at c
  have l := count C ht
  have u := count D hs
  omega

theorem graft {x : Labelled t r} {y : Labelled s r} {i j : ℕ} (J : Join t s n a)
    (ht : 2 ≤ t) (hs : 2 ≤ s) (hx : freedom x i) (hy : freedom y j) :
    freedom (J.glue x y) (i+j) := by
  obtain ⟨C,hx,rfl⟩ := hx
  obtain ⟨D,hy,rfl⟩ := hy
  let G := reconstruct (J.glue x y).proj
  have e : G.coord = project (J.glue x y).proj := reconstruct_coord _
  have h : Grafted J C D G := by rw [Grafted,e,labelled_clutch,hx,hy]
  exact ⟨G,e.symm,additive h ht hs⟩

def valence {C : Tree m} (U : C.Vertex) := Fintype.card {i // Tree.Canonical U i} + 1

theorem valence_formula {C : Tree m} (U : C.Vertex) :
    valence U = Fintype.card (Tree.Slot U) + 3 := by
  rw [valence,← Fintype.card_congr (Tree.split_slot U),Fintype.card_sum,Fintype.card_bool]

def fourValent (x : Labelled m r) : Prop :=
  ∃ C : Tree m, project x.proj = C.coord ∧
    ∃ V : C.Vertex, valence V = 4 ∧ ∀ W : C.Vertex, W ≠ V → valence W = 3

theorem four_of_one {x : Labelled m r} (h : freedom x 1) : fourValent x := by
  obtain ⟨C,hc,c⟩ := h
  obtain ⟨⟨V,i⟩,u⟩ := Fintype.card_eq_one_iff.mp c
  refine ⟨C,hc,V,?_,?_⟩
  · have v : Fintype.card (Tree.Slot V) = 1 := Fintype.card_eq_one_iff.mpr
      ⟨i,fun j => sigma_mk_injective (u ⟨V,j⟩)⟩
    rw [valence_formula,v]
  intro W e
  have empty : IsEmpty (Tree.Slot W) := ⟨fun j => e (congrArg Sigma.fst (u ⟨W,j⟩))⟩
  rw [valence_formula,Fintype.card_eq_zero]

theorem central_smooth (x : Labelled 3 r) (h : x.proj ∈ Set.range Roots.toStable) :
    freedom x 1 := by
  let C := reconstruct x.proj
  have empty : IsEmpty C.Node :=
    ⟨fun V => V.property ((Collar.smooth_iff _).mp h _ V.val.property)⟩
  refine ⟨C,(reconstruct_coord _).symm,?_⟩
  have e := count C (by decide)
  rw [Fintype.card_congr (C.split_root (by decide)),Fintype.card_option,
    Fintype.card_eq_zero_iff.mpr empty] at e
  omega

theorem central_nodal (x : Labelled 3 r) (h : x.proj ∉ Set.range Roots.toStable) :
    freedom x 0 := by
  let C := reconstruct x.proj
  rw [Collar.smooth_iff] at h
  push Not at h
  obtain ⟨V,hV,b⟩ := h
  have p : 0 < Fintype.card C.Node := Fintype.card_pos_iff.mpr ⟨⟨⟨V,hV⟩,b⟩⟩
  refine ⟨C,(reconstruct_coord _).symm,?_⟩
  have e := count C (by decide)
  rw [Fintype.card_congr (C.split_root (by decide)),Fintype.card_option] at e
  omega

end LeanK6.Divisibility.RootForms.Strata
end
