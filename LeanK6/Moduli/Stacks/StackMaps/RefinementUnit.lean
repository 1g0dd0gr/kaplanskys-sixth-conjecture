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

namespace LocalRefinement

variable (R : LocalRefinement A B) [LocallyPathConnectedSpace B.Obj]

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

omit [LocallyPathConnectedSpace B.Obj] in
theorem down_continuous (i : B.Obj) :
    Continuous (fun t : R.U i =>
      (⟨_,_,eqToHom (R.above t.property)⟩ : Orbifold.Arrow B.Obj)) := by
  have e {u v : B.Obj} (p : v = u) : (⟨v,u,eqToHom p⟩ : Orbifold.Arrow B.Obj) = ⟨u,u,𝟙 u⟩ :=
    by subst v; rfl
  simp only [e]
  exact B.unit.comp continuous_subtypeVal

def downAt (h : x ∈ R.U i) :
    R.proj.induced.obj (R.localMap.pt (i:=i) h) ⟶ B.vertex x :=
  B.jump (eqToHom (R.above h))

omit [LocallyPathConnectedSpace B.Obj] in
theorem down_change (h : x ∈ R.U i) (k : y ∈ R.U j) (f : x ⟶ y) :
    R.proj.induced.map (R.localMap.change h k f) ≫ R.downAt k = R.downAt h ≫ B.jump f := by
  change R.proj.induced.map (A.jump (R.liftArrow h k f)) ≫
    B.jump (eqToHom (R.above k)) = B.jump (eqToHom (R.above h)) ≫ B.jump f
  rw [R.proj.map_jump,R.proj_liftArrow,← B.jump_comp,← B.jump_comp]
  simp only [Category.assoc,eqToHom_trans,eqToHom_refl,Category.comp_id]

omit [LocallyPathConnectedSpace B.Obj] in
theorem down_same (h : x ∈ R.U i) (k : x ∈ R.U j) :
    R.proj.induced.map (R.localMap.change h k (𝟙 x)) ≫ R.downAt k = R.downAt h := by
  rw [R.down_change,B.jump_id,Category.comp_id]

omit [LocallyPathConnectedSpace B.Obj] in
theorem down_piece (p : Path x y) (h : x ∈ R.U i) (k : y ∈ R.U i) (m : range p ⊆ R.U i) :
    R.proj.induced.map (R.localMap.piece h k) ≫ R.downAt k = R.downAt h ≫ B.segment ⟦p⟧ := by
  let q := restrictedPath p h k m
  rw [R.localMap.piece_path _ _ q,R.proj.map_segment]
  exact B.square (q.map (R.down_continuous i))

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

end LocalRefinement
end LeanK6.Divisibility.Orbifold.Atlas
end
