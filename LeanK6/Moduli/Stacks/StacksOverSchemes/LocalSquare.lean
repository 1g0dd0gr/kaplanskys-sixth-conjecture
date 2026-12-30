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

public import LeanK6.Moduli.Stacks.StackMaps.RefinementPath
public import LeanK6.Moduli.Stacks.StackMaps.Transformation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
open scoped CategoryTheory.Prod Classical
set_option synthInstance.maxSize 7000

universe u v

open Set Filter Topology Orbifold ChartMaps
open LeanK6.PeriodMaps.Atlas

variable {A B C D : Orbifold.Atlas}

def via (L : A.Map B) (M : B.Map C) : A.Map C where
  base := L.base ⋙ M.base
  objects := M.objects.comp L.objects
  arrows := M.arrows.comp L.arrows

theorem via_path (L : A.Map B) (M : B.Map C) {x y : A.Orb} (f : x ⟶ y) :
    M.induced.map (L.induced.map f) = (via L M).induced.map f := by
  refine A.induction (fun {_ _} g => M.induced.map (L.induced.map g) =
    (via L M).induced.map g) ?_ ?_ ?_ f
  · intro x y p
    rw [L.map_segment,M.map_segment,(via L M).map_segment,← Path.Homotopic.Quotient.map_comp]
    rfl
  · intro x y g
    rw [L.map_jump,M.map_jump,(via L M).map_jump]
    rfl
  intro x y z a b h k
  rw [L.induced.map_comp,M.induced.map_comp,(via L M).induced.map_comp,h,k]

theorem via_induced (L : A.Map B) (M : B.Map C) :
    L.induced ⋙ M.induced = (via L M).induced :=
  CategoryTheory.Functor.hext (fun _ => rfl) (fun _ _ p => heq_of_eq (via_path L M p))

structure LocalSquare (L : A.Map B) (F : ChartMaps.LocalMap B C) (R : A.Map C) where
  app : ∀ {i : B.Obj} {x : A.Obj} (h : L.base.obj x ∈ F.U i),
    F.obj i ⟨L.base.obj x,h⟩ ⟶ R.base.obj x
  natural : ∀ {i j : B.Obj} {x y : A.Obj} (h : L.base.obj x ∈ F.U i)
    (k : L.base.obj y ∈ F.U j) (a : x ⟶ y),
    F.arrow h k (L.base.map a) ≫ app k = app h ≫ R.base.map a
  continuous : ∀ i, Continuous (fun t : ↥(L.base.obj ⁻¹' F.U i) =>
    (⟨_,_,app t.property⟩ : Orbifold.Arrow C.Obj))

namespace LocalSquare

variable {L : A.Map B} {F : ChartMaps.LocalMap B C} {R : A.Map C}
  (η : LocalSquare L F R) {i j : B.Obj} {x y : A.Obj}

def edge (h : L.base.obj x ∈ F.U i) : F.pt h ⟶ C.vertex (R.base.obj x) :=
  C.jump (η.app h)

theorem change (h : L.base.obj x ∈ F.U i) (k : L.base.obj y ∈ F.U j) (a : x ⟶ y) :
    F.change h k (L.base.map a) ≫ η.edge k = η.edge h ≫ C.jump (R.base.map a) := by
  unfold ChartMaps.LocalMap.change edge
  rw [← C.jump_comp,← C.jump_comp,η.natural h k a]

theorem change_id (h : L.base.obj x ∈ F.U i) (k : L.base.obj x ∈ F.U j) :
    F.change h k (𝟙 _) ≫ η.edge k = η.edge h := by
  simpa only [L.base.map_id,R.base.map_id,C.jump_id,Category.comp_id] using η.change h k (𝟙 x)

theorem piece (p : Path x y) (h : L.base.obj x ∈ F.U i) (k : L.base.obj y ∈ F.U i)
    (m : range p ⊆ L.base.obj ⁻¹' F.U i) :
    F.piece h k ≫ η.edge k = η.edge h ≫ C.segment ⟦p.map R.objects⟧ := by
  let q := Orbifold.Atlas.LocalRefinement.restrictedPath p (U:=L.base.obj ⁻¹' F.U i) h k m
  have t : Continuous (fun a : ↥(L.base.obj ⁻¹' F.U i) => (⟨L.base.obj a.val,a.property⟩ : F.U i)) :=
    (L.objects.comp continuous_subtypeVal).subtype_mk _
  rw [F.piece_path h k (q.map t)]
  exact C.square (q.map (η.continuous i))

def component (x : A.Obj) : F.atPoint (L.base.obj x) ⟶ C.vertex (R.base.obj x) :=
  η.edge (F.mem _)

theorem step (p : Path x y) (h : L.base.obj x ∈ F.U i) (k : L.base.obj y ∈ F.U i)
    (m : range p ⊆ L.base.obj ⁻¹' F.U i) :
    F.step h k ≫ η.component y = η.component x ≫ C.segment ⟦p.map R.objects⟧ := by
  unfold ChartMaps.LocalMap.step component
  rw [Category.assoc,Category.assoc,η.change_id,η.piece p h k m,← Category.assoc,η.change_id]

variable [LocallyPathConnectedSpace B.Obj]

def induced : L.induced ⋙ F.induced ⟶ R.induced where
  app z := η.component (A.point z)
  naturality X Y f := by
    refine A.naturality (F:=L.induced ⋙ F.induced) (G:=R.induced)
      (fun z => η.component (A.point z)) ?_ ?_ f
    · intro x y p
      refine Orbifold.Atlas.LocalRefinement.segment_naturality (fun i => L.base.obj ⁻¹' F.U i)
        (fun i => (F.op i).preimage L.objects) (fun a => ⟨_,F.mem _⟩)
        (L.induced ⋙ F.induced) R.induced (fun z => η.component (A.point z)) ?_ p
      intro s t q i m
      have h := m ⟨0,q.source⟩
      have k := m ⟨1,q.target⟩
      have inc : range (q.map L.objects) ⊆ F.U i := by
        rintro _ ⟨z,rfl⟩
        exact m (mem_range_self z)
      rw [CategoryTheory.Functor.comp_map,L.map_segment,R.map_segment]
      exact (congrArg (· ≫ η.component t) (F.map_inside (q.map L.objects) h k inc)).trans
        (η.step q h k m)
    · intro x y a
      rw [CategoryTheory.Functor.comp_map,L.map_jump,R.map_jump,F.map_jump]
      exact η.change (F.mem _) (F.mem _) a

end LocalSquare

end LeanK6.Divisibility.Algebraic.Fibered
end
