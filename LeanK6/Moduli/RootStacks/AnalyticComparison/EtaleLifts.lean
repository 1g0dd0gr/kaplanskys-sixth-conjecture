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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleRealization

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

open Algebraic RootAlgebra

namespace Bundled
variable {m r : ℕ}

abbrev Domain (x : (Bundle.objects m r).Pt S.unop) := Gather.sieve (Z:=S) (Bundle.Object r) x

theorem charted (x : (Bundle.objects m r).Pt S.unop) (f : T ⟶ S) (h : Domain x f) :
    ∃ y : Local m r T, embed y = Affine.push f.unop.hom x := by
  rcases h with ⟨i,y,e⟩
  exact ⟨coordinate i y,(embed_coordinate (S:=T) i y).trans e⟩

def chooseChart (x : (Bundle.objects m r).Pt S.unop) (f : T ⟶ S) (h : Domain x f) :
    Local m r T := (charted x f h).choose

theorem chart_eq (x : (Bundle.objects m r).Pt S.unop) (f : T ⟶ S) (h : Domain x f) :
    embed (chooseChart x f h) = Affine.push f.unop.hom x := (charted x f h).choose_spec

theorem chart_change (x : (Bundle.objects m r).Pt S.unop) (f : T ⟶ S) (h : Domain x f)
    (g : U ⟶ T) :
    embed ((chooseChart x f h).pull g) =
      embed (chooseChart x (g ≫ f) ((Domain x).downward_closed h g)) := by
  rw [embed_pull,chart_eq,chart_eq]
  rfl

variable [Fact (2 ≤ m)] [NeZero r]

def lift (x : (Bundle.objects m r).Pt S.unop) : Section (roots m r) S where
  domain := Domain x
  cover := Gather.covering _ _
  obj f h := chooseChart x f h
  change f h g := jump (chart_change x f h g)
  self _ _ := jump_id _
  cocycle f h g k := chain_jump (chart_change x f h g) k _ _

theorem lift_pull (x : (Bundle.objects m r).Pt S.unop) (f : T ⟶ S) :
    (lift (S:=S) x).restrict f = lift (S:=T) (Affine.push f.unop.hom x) := rfl

def atlasFamily (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    Algebraic.Fibered.Family (Etale.base m r) (Bundle.objects m r) where
  obj {K} _ _ x := lift (S:=op (CommAlgCat.of ℂ K)) x
  base _ _ := 𝟙 _
  unit _ := rfl
  chain φ ψ x := by
    change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    rw [Category.id_comp,Category.id_comp]

omit [Fact (2 ≤ m)] [NeZero r] in
theorem chart_embedded (x : Local m r S) (f : T ⟶ S) (h : Domain (embed x) f) :
    embed (x.pull f) = embed (chooseChart (embed x) f h) :=
  (embed_pull x f).trans (chart_eq _ _ _).symm

def liftChart (x : Local m r S) : Section.single (A:=roots m r) x ⟶ lift (embed x) where
  app f _ h := jump (chart_embedded x f h)
  natural f _ h g := by
    refine (chain_jump (chart_embedded x f h) g (chart_change _ _ _ g)
      (chart_embedded x (g ≫ f) _)).trans (Category.id_comp _).symm

theorem atlas_local (S : Site) (x : (Etale.base m r).fiber S.unop) :
    ∃ R : Sieve S, R ∈ etaleTopology S ∧ ∀ {T : Site} (f : T ⟶ S), R f →
      ∃ z : (Bundle.objects m r).Pt T.unop,
      Nonempty ((atlasFamily m r).obj z ⟶ ((Etale.base m r).pull f.unop.hom).obj x) := by
  obtain ⟨R,hR,h⟩ := etale_local (S:=S) (m:=m) (r:=r) x
  refine ⟨R,hR,?_⟩
  intro T f hf
  obtain ⟨y,⟨e⟩⟩ := h f hf
  exact ⟨embed y,⟨inv (liftChart y) ≫ e.hom⟩⟩

end Bundled

end LeanK6.Divisibility.RootComparison.Etale
end
