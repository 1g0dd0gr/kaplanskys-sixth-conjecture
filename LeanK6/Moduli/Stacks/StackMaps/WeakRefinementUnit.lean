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

public import LeanK6.Moduli.Stacks.StackMaps.WeakRefinementLocal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Orbifold.Atlas
open Set Filter Topology
open CategoryTheory ChartMaps LeanK6.PeriodMaps.Atlas
set_option synthInstance.maxSize 7000

variable {A B : Orbifold.Atlas}

namespace WeakRefinement

open LocalRefinement

variable (R : WeakRefinement A B)
section Up

variable {i j : B.Obj} {x y : A.Obj}

def pre (i : B.Obj) : Set A.Obj := R.proj.base.obj ⁻¹' R.U i

def upArrow (h : R.proj.base.obj x ∈ R.U i) : x ⟶ R.lift i ⟨_,h⟩ :=
  R.proj.base.preimage (inv (R.link h))

theorem proj_upArrow (h : R.proj.base.obj x ∈ R.U i) :
    R.proj.base.map (R.upArrow h) = inv (R.link h) :=
  R.proj.base.map_preimage _

theorem up_continuous (i : B.Obj) :
    Continuous (fun t : R.pre i =>
      (⟨_,_,R.upArrow (x:=t.val) (i:=i) t.property⟩ : Orbifold.Arrow A.Obj)) := by
  apply R.continuous_family
  · exact continuous_subtypeVal
  · exact (R.lift i).continuous.comp
      ((R.proj.objects.comp continuous_subtypeVal).subtype_mk _)
  · have hs : Continuous (fun t : R.pre i =>
        (⟨R.proj.base.obj t.val,t.property⟩ : R.U i)) :=
      (R.proj.objects.comp continuous_subtypeVal).subtype_mk _
    simp only [Map.onArrow,R.proj_upArrow]
    exact R.ops.inverse ((R.continuous_link i).comp hs)

def upAt (h : R.proj.base.obj x ∈ R.U i) :
    A.vertex x ⟶ R.localMap.pt (i:=i) h := A.jump (R.upArrow h)

theorem up_change (h : R.proj.base.obj x ∈ R.U i) (k : R.proj.base.obj y ∈ R.U j)
    (f : x ⟶ y) :
    A.jump f ≫ R.upAt k = R.upAt h ≫ R.localMap.change h k (R.proj.base.map f) := by
  unfold upAt ChartMaps.LocalMap.change
  rw [← A.jump_comp,← A.jump_comp]
  apply congrArg A.jump
  apply R.proj.base.map_injective
  change R.proj.base.map (f ≫ R.upArrow k) =
    R.proj.base.map (R.upArrow h ≫ R.liftArrow h k (R.proj.base.map f))
  simp only [Functor.map_comp,R.proj_upArrow,R.proj_liftArrow,IsIso.inv_hom_id_assoc]

theorem up_same (h : R.proj.base.obj x ∈ R.U i) (k : R.proj.base.obj x ∈ R.U j) :
    R.upAt h ≫ R.localMap.change h k (𝟙 _) = R.upAt k := by
  have e := R.up_change h k (𝟙 x)
  rw [R.proj.base.map_id,A.jump_id,Category.id_comp] at e
  exact e.symm

theorem up_piece (p : Path x y) (h : R.proj.base.obj x ∈ R.U i)
    (k : R.proj.base.obj y ∈ R.U i) (m : range p ⊆ R.pre i) :
    A.segment ⟦p⟧ ≫ R.upAt k = R.upAt h ≫ R.localMap.piece h k := by
  let q := restrictedPath (U:=R.pre i) p h k m
  have s : Continuous (fun t : R.pre i => (⟨R.proj.base.obj t.val,t.property⟩ : R.U i)) :=
    (R.proj.objects.comp continuous_subtypeVal).subtype_mk _
  rw [R.localMap.piece_path h k (q.map s)]
  exact A.square (q.map (R.up_continuous i))

end Up

variable [LocallyPathConnectedSpace B.Obj]

def inverse : B.Orb ⥤ A.Orb := R.localMap.induced

def up (p : A.Orb) : p ⟶ R.inverse.obj (R.proj.induced.obj p) :=
  R.upAt (x:=A.point p) (R.mem _)

theorem up_short {x y : A.Obj} (p : Path x y) (i : B.Obj) (m : range p ⊆ R.pre i) :
    A.segment ⟦p⟧ ≫ R.up (A.vertex y) =
      R.up (A.vertex x) ≫ R.inverse.map (R.proj.induced.map (A.segment ⟦p⟧)) := by
  have h : R.proj.base.obj x ∈ R.U i := m ⟨0,p.source⟩
  have k : R.proj.base.obj y ∈ R.U i := m ⟨1,p.target⟩
  have t : range (p.map R.proj.objects) ⊆ R.U i := by
    rintro _ ⟨w,rfl⟩
    exact m (mem_range_self w)
  rw [R.proj.map_segment]
  change A.segment ⟦p⟧ ≫ R.upAt (x:=y) (R.mem _) =
    R.upAt (x:=x) (R.mem _) ≫ R.localMap.induced.map (B.segment ⟦p.map R.proj.objects⟧)
  rw [R.localMap.map_inside _ h k t,LocalMap.step,
    ← Category.assoc,R.up_same (R.mem _) h,← Category.assoc,← R.up_piece p h k m,
    Category.assoc,R.up_same k (R.mem _)]

theorem up_segment {x y : A.Obj} (p : Path.Homotopic.Quotient x y) :
    A.segment p ≫ R.up (A.vertex y) =
      R.up (A.vertex x) ≫ R.inverse.map (R.proj.induced.map (A.segment p)) :=
  segment_naturality (A:=A) (B:=A) R.pre (fun i => (R.op i).preimage R.proj.objects)
    (fun x => ⟨R.proj.base.obj x,R.mem _⟩) (𝟭 A.Orb) (R.proj.induced ⋙ R.inverse)
    R.up R.up_short p

theorem up_jump {x y : A.Obj} (f : x ⟶ y) :
    A.jump f ≫ R.up (A.vertex y) =
      R.up (A.vertex x) ≫ R.inverse.map (R.proj.induced.map (A.jump f)) := by
  unfold inverse
  rw [R.proj.map_jump,R.localMap.map_jump]
  exact R.up_change (R.mem _) (R.mem _) f

def unitIso : 𝟭 A.Orb ≅ R.proj.induced ⋙ R.inverse :=
  NatIso.ofComponents (fun x => asIso (R.up x))
    (fun f => A.naturality (F:=𝟭 A.Orb) (G:=R.proj.induced ⋙ R.inverse)
      R.up R.up_segment R.up_jump f)

variable {x y i j : B.Obj}

def downAt (h : x ∈ R.U i) :
    R.proj.induced.obj (R.localMap.pt (i:=i) h) ⟶ B.vertex x :=
  B.jump (R.link h)

omit [LocallyPathConnectedSpace B.Obj] in
theorem down_change (h : x ∈ R.U i) (k : y ∈ R.U j) (f : x ⟶ y) :
    R.proj.induced.map (R.localMap.change h k f) ≫ R.downAt k = R.downAt h ≫ B.jump f := by
  change R.proj.induced.map (A.jump (R.liftArrow h k f)) ≫
    B.jump (R.link k) = B.jump (R.link h) ≫ B.jump f
  rw [R.proj.map_jump,R.proj_liftArrow,← B.jump_comp,← B.jump_comp]
  simp only [Category.assoc,IsIso.inv_hom_id,Category.comp_id]

omit [LocallyPathConnectedSpace B.Obj] in
theorem down_same (h : x ∈ R.U i) (k : x ∈ R.U j) :
    R.proj.induced.map (R.localMap.change h k (𝟙 x)) ≫ R.downAt k = R.downAt h := by
  rw [R.down_change,B.jump_id,Category.comp_id]

omit [LocallyPathConnectedSpace B.Obj] in
theorem down_piece (p : Path x y) (h : x ∈ R.U i) (k : y ∈ R.U i) (m : range p ⊆ R.U i) :
    R.proj.induced.map (R.localMap.piece h k) ≫ R.downAt k = R.downAt h ≫ B.segment ⟦p⟧ := by
  let q := restrictedPath p h k m
  rw [R.localMap.piece_path _ _ q,R.proj.map_segment]
  exact B.square (q.map (R.continuous_link i))

def down (p : B.Orb) : R.proj.induced.obj (R.inverse.obj p) ⟶ p :=
  R.downAt (R.mem (B.point p))

theorem down_short (p : Path x y) (i : B.Obj) (m : range p ⊆ R.U i) :
    R.proj.induced.map (R.inverse.map (B.segment ⟦p⟧)) ≫ R.down (B.vertex y) =
      R.down (B.vertex x) ≫ B.segment ⟦p⟧ := by
  have h : x ∈ R.U i := m ⟨0,p.source⟩
  have k : y ∈ R.U i := m ⟨1,p.target⟩
  change R.proj.induced.map (R.localMap.induced.map (B.segment ⟦p⟧)) ≫ R.downAt (R.mem y) =
    R.downAt (R.mem x) ≫ B.segment ⟦p⟧
  rw [R.localMap.map_inside _ h k m,LocalMap.step,Functor.map_comp,Functor.map_comp,
    Category.assoc,Category.assoc,R.down_same k (R.mem y),R.down_piece p h k m,
    ← Category.assoc,R.down_same (R.mem x) h]

theorem down_segment (p : Path.Homotopic.Quotient x y) :
    R.proj.induced.map (R.inverse.map (B.segment p)) ≫ R.down (B.vertex y) =
      R.down (B.vertex x) ≫ B.segment p :=
  segment_naturality (A:=B) (B:=B) R.U R.op (fun x => ⟨x,R.mem x⟩)
    (R.inverse ⋙ R.proj.induced) (𝟭 B.Orb) R.down R.down_short p

theorem down_jump (f : x ⟶ y) :
    R.proj.induced.map (R.inverse.map (B.jump f)) ≫ R.down (B.vertex y) =
      R.down (B.vertex x) ≫ B.jump f := by
  unfold inverse
  rw [R.localMap.map_jump]
  exact R.down_change (R.mem x) (R.mem y) f

def counitIso : R.inverse ⋙ R.proj.induced ≅ 𝟭 B.Orb :=
  NatIso.ofComponents (fun x => asIso (R.down x))
    (fun f => B.naturality (F:=R.inverse ⋙ R.proj.induced) (G:=𝟭 B.Orb)
      R.down R.down_segment R.down_jump f)

end WeakRefinement
end LeanK6.Divisibility.Orbifold.Atlas
end
