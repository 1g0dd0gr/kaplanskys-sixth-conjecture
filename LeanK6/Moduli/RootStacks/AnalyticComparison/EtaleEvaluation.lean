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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleGroupoid
public import LeanK6.Moduli.Stacks.StacksOverSchemes.SiteCoverIff

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

namespace Section
variable {A : Atlas} [A.Prestack]

def basicMap {x y : A.Obj S} (p : x ⟶ y) : single x ⟶ single y where
  app f _ _ := A.map f p
  natural f _ _ g := by
    change A.map g (A.map f p) ≫ 𝟙 _ = 𝟙 _ ≫ A.map (g ≫ f) p
    rw [A.chain]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

def includeCharts (A : Atlas) [A.Prestack] (S : Site) : A.Obj S ⥤ Section A S where
  obj := single
  map := basicMap
  map_id x := Hom.ext fun f _ _ => A.map_id f x
  map_comp {x y z} p q := by
    apply Hom.ext
    intro T f hx hz
    exact (A.map_comp f p q).trans
      (app_comp (basicMap p) (basicMap q) f hx (Sieve.top_apply _) hz).symm

def atBase {x y : A.Obj S} (p : single x ⟶ single y) : x ⟶ y :=
  p.app (𝟙 S) (Sieve.top_apply _) (Sieve.top_apply _)

def chartsFull (A : Atlas) [A.Prestack] (S : Site) : (includeCharts A S).FullyFaithful where
  preimage p := atBase p
  preimage_map p := A.unit p
  map_preimage p := by
    apply Hom.ext
    intro T f hx hy
    have e := p.natural (𝟙 S) (Sieve.top_apply _) (Sieve.top_apply _) f
    change A.map f (atBase p) ≫ 𝟙 _ = 𝟙 _ ≫ p.app f hx hy at e
    rw [Category.comp_id,Category.id_comp] at e
    exact e

variable (F : Section A S)

def localMap (f : T ⟶ S) (h : F.domain f) :
    single (F.obj f h) ⟶ F.restrict f := by
  refine ⟨fun g _ _ => F.change f h g,?_⟩
  intro U V g _ _ k
  exact (F.cocycle f h g k).trans (Category.id_comp _).symm

def localIso (f : T ⟶ S) (h : F.domain f) :
    single (F.obj f h) ≅ F.restrict f := asIso (F.localMap f h)

theorem locally_chart : ∃ R : Sieve S, R ∈ etaleTopology S ∧ ∀ {T : Site} (f : T ⟶ S),
    R f → ∃ x : A.Obj T, Nonempty (single x ≅ F.restrict f) :=
  ⟨F.domain,F.cover,fun f hf => ⟨_,⟨F.localIso f hf⟩⟩⟩

end Section

namespace Atlas
open SiteCover
variable (A : Atlas) [A.Prestack]

omit [A.Prestack] in
theorem supported (F : Section A complexPoint) : F.domain (𝟙 complexPoint) :=
  etale_le_pointTopology _ F.cover _

def evaluate : Section A complexPoint ⥤ A.Obj complexPoint where
  obj F := F.obj (𝟙 _) (supported A F)
  map {F G} p := p.app (𝟙 _) (supported A F) (supported A G)
  map_comp {F G H} p q := Section.app_comp p q _ (supported A F) (supported A G) (supported A H)

def unitPoint : 𝟭 (A.Obj complexPoint) ≅ Section.includeCharts A complexPoint ⋙ A.evaluate :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ A.map (𝟙 _) _
    rw [Category.comp_id,Category.id_comp,A.unit]; rfl)

def counitPoint : A.evaluate ⋙ Section.includeCharts A complexPoint ≅ 𝟭 (Section A complexPoint) :=
  NatIso.ofComponents (fun F => F.localIso (𝟙 _) (supported A F))
    (fun {F G} p => by
      apply Section.Hom.ext
      intro T g hx hy
      rw [Section.app_comp _ _ _ _ (Sieve.top_apply _) _,
        Section.app_comp _ _ g _ (F.domain.downward_closed (supported A F) g) _]
      exact p.natural (𝟙 _) (supported A F) (supported A G) g)

def complexEquivalence : A.Obj complexPoint ≌ Section A complexPoint :=
  CategoryTheory.Equivalence.mk (Section.includeCharts A complexPoint) A.evaluate A.unitPoint A.counitPoint

end Atlas

end LeanK6.Divisibility.RootComparison.Etale
end
