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

public import LeanK6.Moduli.Stacks.StackMaps.RefinementLocal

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

theorem segment_naturality {J : Type} (U : J → Set A.Obj)
    (op : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, x ∈ U i)
    (F G : A.Orb ⥤ B.Orb) (η : ∀ x : A.Orb, F.obj x ⟶ G.obj x)
    (short : ∀ {x y : A.Obj} (p : Path x y) (i : J), range p ⊆ U i →
      F.map (A.segment ⟦p⟧) ≫ η (A.vertex y) = η (A.vertex x) ≫ G.map (A.segment ⟦p⟧))
    {x y : A.Obj} (q : Path.Homotopic.Quotient x y) :
    F.map (A.segment q) ≫ η (A.vertex y) = η (A.vertex x) ≫ G.map (A.segment q) := by
  obtain ⟨q,rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  refine PathClasses.path_induction U op cover
    (fun {x y} p =>
      F.map (A.segment ⟦p⟧) ≫ η (A.vertex y) = η (A.vertex x) ≫ G.map (A.segment ⟦p⟧))
    short ?_ ?_ q
  · intro x y z p q h k
    change F.map (A.segment (Path.Homotopic.Quotient.trans ⟦p⟧ ⟦q⟧)) ≫ η (A.vertex z) =
      η (A.vertex x) ≫ G.map (A.segment (Path.Homotopic.Quotient.trans ⟦p⟧ ⟦q⟧))
    rw [A.segment_trans,F.map_comp,G.map_comp,Category.assoc,k,← Category.assoc,h,Category.assoc]
  · intro x y p q h k
    rw [← show (⟦p⟧ : Path.Homotopic.Quotient _ _) = ⟦q⟧ from _root_.Quotient.sound h]
    exact k

def restrictedPath {T : Type} [TopologicalSpace T] {x y : T} {U : Set T} (p : Path x y)
    (h : x ∈ U) (k : y ∈ U) (m : range p ⊆ U) : Path (⟨x,h⟩ : U) ⟨y,k⟩ :=
  ⟨⟨fun t => ⟨p t,m (mem_range_self t)⟩,p.continuous.subtype_mk _⟩,
    Subtype.ext p.source,Subtype.ext p.target⟩

variable (R : LocalRefinement A B) {i j : B.Obj} {x y : A.Obj}

def pre (i : B.Obj) : Set A.Obj := R.proj.base.obj ⁻¹' R.U i

def upArrow (h : R.proj.base.obj x ∈ R.U i) : x ⟶ R.lift i ⟨_,h⟩ :=
  R.proj.base.preimage (eqToHom (R.above h).symm)

theorem proj_upArrow (h : R.proj.base.obj x ∈ R.U i) :
    R.proj.base.map (R.upArrow h) = eqToHom (R.above h).symm :=
  R.proj.base.map_preimage _

theorem on_upArrow (h : R.proj.base.obj x ∈ R.U i) :
    R.proj.onArrow ⟨_,_,R.upArrow h⟩ =
      ⟨R.proj.base.obj x,R.proj.base.obj x,𝟙 _⟩ := by
  rw [Map.onArrow,R.proj_upArrow]
  have e {u v : B.Obj} (p : v = u) : (⟨u,v,eqToHom p.symm⟩ : Orbifold.Arrow B.Obj) = ⟨u,u,𝟙 u⟩ :=
    by subst v; rfl
  exact e (R.above h)

theorem up_continuous (i : B.Obj) :
    Continuous (fun t : R.pre i =>
      (⟨_,_,R.upArrow (x:=t.val) (i:=i) t.property⟩ : Orbifold.Arrow A.Obj)) := by
  apply R.continuous_family
  · exact continuous_subtypeVal
  · exact (R.lift i).continuous.comp
      ((R.proj.objects.comp continuous_subtypeVal).subtype_mk _)
  · simp only [R.on_upArrow]
    exact B.unit.comp (R.proj.objects.comp continuous_subtypeVal)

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
  simp only [Functor.map_comp,R.proj_upArrow,R.proj_liftArrow,eqToHom_trans_assoc,eqToHom_refl,
    Category.id_comp]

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

end LocalRefinement
end LeanK6.Divisibility.Orbifold.Atlas
end
