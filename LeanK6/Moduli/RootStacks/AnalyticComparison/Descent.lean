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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.Family

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootComparison
open CategoryTheory LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical

variable {A B : Orbifold.Atlas} {Y Z W : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W]

structure Cover (Y : Type) [TopologicalSpace Y] where
  I : Type
  U : I → Set Y
  isOpen : ∀ i, IsOpen (U i)
  covers : ∀ t, ∃ i, t ∈ U i

namespace Cover
variable (S : Cover Y)

def pick (t : Y) : S.I := (S.covers t).choose

theorem mem (t : Y) : t ∈ S.U (S.pick t) := (S.covers t).choose_spec

def home (t : Y) : S.U (S.pick t) := ⟨t,S.mem t⟩

def inc (i : S.I) : C(S.U i,Y) := ⟨Subtype.val,continuous_subtypeVal⟩

def fst (i j : S.I) : C(↥(S.U i ∩ S.U j),S.U i) :=
  ⟨fun t => ⟨t.val,t.property.1⟩,continuous_subtypeVal.subtype_mk _⟩

def snd (i j : S.I) : C(↥(S.U i ∩ S.U j),S.U j) :=
  ⟨fun t => ⟨t.val,t.property.2⟩,continuous_subtypeVal.subtype_mk _⟩

theorem near_on {i j : S.I} {t : Y} (hi : t ∈ S.U i) (hj : t ∈ S.U j) {f : Y → Z}
    (h : Near (fun x : ↥(S.U i ∩ S.U j) => f x) ⟨t,hi,hj⟩) : Near f t :=
  (Near.on_open ((S.isOpen i).inter (S.isOpen j)) ⟨hi,hj⟩).mp h

theorem near_fst {i j : S.I} {t : Y} (hi : t ∈ S.U i) (hj : t ∈ S.U j)
    {f : S.U i → Z} (h : Near (fun x => f (S.fst i j x)) ⟨t,hi,hj⟩) :
    Near f ⟨t,hi⟩ := by
  let g : Y → Z := fun y => if hy : y ∈ S.U i then f ⟨y,hy⟩ else f ⟨t,hi⟩
  have h' : Near g t := S.near_on hi hj (h.congr (Filter.Eventually.of_forall (fun z =>
    by simp [g,z.property.1,fst])))
  exact ((Near.on_open (S.isOpen i) hi).mpr h').congr
    (Filter.Eventually.of_forall (fun z => by simp [g,z.property]))

theorem eventually_on {i : S.I} {t : Y} (hi : t ∈ S.U i) {P : S.U i → Prop}
    (h : ∀ᶠ z in 𝓝 (⟨t,hi⟩ : S.U i), P z) :
    ∀ᶠ z in 𝓝 t, ∃ hz : z ∈ S.U i, P ⟨z,hz⟩ := by
  have a := (S.isOpen i).isOpenEmbedding_subtypeVal.image_mem_nhds.mpr h
  exact Filter.Eventually.mono a (by rintro _ ⟨z,hz,rfl⟩; exact ⟨z.property,hz⟩)

end Cover

variable [Regular A] {S : Cover Y}

structure Descent (A : Orbifold.Atlas) [Regular A] (S : Cover Y) where
  part : ∀ i, Family A (S.U i)
  change : ∀ i j, (part i).restrict (S.fst i j) ⟶ (part j).restrict (S.snd i j)
  cocycle : ∀ i j k t (hi : t ∈ S.U i) (hj : t ∈ S.U j) (hk : t ∈ S.U k),
    (change i j).app ⟨t,hi,hj⟩ ≫ (change j k).app ⟨t,hj,hk⟩ =
      (change i k).app ⟨t,hi,hk⟩

namespace Descent
variable (F G H : Descent A S)

def atOverlap {i j : S.I} {t : Y} (hi : t ∈ S.U i) (hj : t ∈ S.U j) :
    (F.part i).obj ⟨t,hi⟩ ⟶ (F.part j).obj ⟨t,hj⟩ :=
  (F.change i j).app ⟨t,hi,hj⟩

theorem comp_at {i j k : S.I} {t : Y} (hi : t ∈ S.U i) (hj : t ∈ S.U j) (hk : t ∈ S.U k) :
    F.atOverlap hi hj ≫ F.atOverlap hj hk = F.atOverlap hi hk :=
  F.cocycle i j k t hi hj hk

@[simp] theorem id_at {i : S.I} {t : Y} (hi : t ∈ S.U i) :
    F.atOverlap hi hi = 𝟙 _ := by
  rw [← cancel_mono (F.atOverlap hi hi),F.comp_at,Category.id_comp]

@[simp] theorem inv_at {i j : S.I} {t : Y} (hi : t ∈ S.U i) (hj : t ∈ S.U j) :
    inv (F.atOverlap hi hj) = F.atOverlap hj hi := by
  apply Eq.symm
  exact IsIso.eq_inv_of_hom_inv_id ((F.comp_at hi hj hi).trans (F.id_at _))

structure Hom where
  localMap : ∀ i, F.part i ⟶ G.part i
  agree : ∀ {i j : S.I} {t : Y} (hi : t ∈ S.U i) (hj : t ∈ S.U j),
    (localMap i).app ⟨t,hi⟩ ≫ G.atOverlap hi hj =
      F.atOverlap hi hj ≫ (localMap j).app ⟨t,hj⟩

namespace Hom
variable {F G H}

@[ext] theorem ext {f g : Hom F G} (h : ∀ i, f.localMap i = g.localMap i) : f = g := by
  cases f
  cases g
  congr
  exact funext h

def id (F : Descent A S) : Hom F F where
  localMap _ := 𝟙 _
  agree _ _ := by simp

def comp (f : Hom F G) (g : Hom G H) : Hom F H where
  localMap i := f.localMap i ≫ g.localMap i
  agree hi hj := by
    rw [Family.app_comp,Family.app_comp,Category.assoc,g.agree hi hj,← Category.assoc,
      f.agree hi hj,Category.assoc]

def inverse (f : Hom F G) : Hom G F where
  localMap i := inv (f.localMap i)
  agree hi hj := by
    rw [Family.app_inv,Family.app_inv]
    apply (cancel_epi ((f.localMap _).app ⟨_,hi⟩)).mp
    rw [IsIso.hom_inv_id_assoc,← Category.assoc,f.agree hi hj,Category.assoc,
      IsIso.hom_inv_id,Category.comp_id]

end Hom

instance groupoid : Groupoid.{0} (Descent A S) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  inv := Hom.inverse
  id_comp p := Hom.ext (fun i => Category.id_comp (p.localMap i))
  comp_id p := Hom.ext (fun i => Category.comp_id (p.localMap i))
  assoc p q r := Hom.ext (fun i => Category.assoc (p.localMap i) (q.localMap i) (r.localMap i))
  inv_comp p := Hom.ext (fun i => IsIso.inv_hom_id (p.localMap i))
  comp_inv p := Hom.ext (fun i => IsIso.hom_inv_id (p.localMap i))

def ofFamily (S : Cover Y) (F : Family A Y) : Descent A S where
  part i := F.restrict (S.inc i)
  change _ _ := 𝟙 _
  cocycle _ _ _ _ _ _ _ := Category.id_comp _

def restriction (A : Orbifold.Atlas) [Regular A] (S : Cover Y) : Family A Y ⥤ Descent A S where
  obj F := ofFamily S F
  map p := ⟨fun i => p.restrict (S.inc i),fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm⟩

end Descent

end LeanK6.Divisibility.RootComparison
end
