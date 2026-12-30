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

public import LeanK6.Moduli.NormalizedBoundary.Fixed
public import Mathlib.CategoryTheory.Sigma.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 64000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]
variable {S T U V : Site}

structure Branch (D : Cut m) (r : ℕ) [NeZero r] (S : Site) where
  obj : Ambient m r S
  onBoundary : Fixed D obj

namespace Branch
variable {D : Cut m}

instance groupoid : Groupoid (Branch D r S) where
  Hom X Y := X.obj ⟶ Y.obj
  id X := 𝟙 X.obj
  comp u v := u ≫ v
  inv u := Groupoid.inv u
  id_comp u := Category.id_comp u
  comp_id u := Category.comp_id u
  assoc u v w := Category.assoc u v w
  inv_comp u := Groupoid.inv_comp u
  comp_inv u := Groupoid.comp_inv u

def inclusion (D : Cut m) (r : ℕ) [NeZero r] (S : Site) : Branch D r S ⥤ Object m r S where
  obj X := fixedObject X.onBoundary
  map u := ⟨u,rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def full (D : Cut m) (r : ℕ) [NeZero r] (S : Site) :
    (inclusion D r S).FullyFaithful where
  preimage u := u.map
  preimage_map _ := rfl
  map_preimage _ := Object.Hom.ext rfl

def pull (D : Cut m) (r : ℕ) [NeZero r] (f : T ⟶ S) : Branch D r S ⥤ Branch D r T where
  obj X := ⟨X.obj.restrict f,(fixed_iff _ _).mpr
    (chosen_pull D X.obj ((fixed_iff _ _).mp X.onBoundary) f)⟩
  map {X Y} u := (show X.obj ⟶ Y.obj from u).restrict f
  map_id _ := rfl
  map_comp {X Y _} u v := (show X.obj ⟶ Y.obj from u).restrict_comp v f

def inclusion_pull (D : Cut m) (r : ℕ) [NeZero r] (f : T ⟶ S) :
    inclusion D r S ⋙ Object.pull m r f ≅ pull D r f ⋙ inclusion D r T :=
  NatIso.ofComponents (fun X => asIso (show (fixedObject X.onBoundary).restrict f ⟶
      (inclusion D r T).obj ((pull D r f).obj X) from
        ⟨𝟙 (X.obj.restrict f),Components.pull_oneAt D f⟩))
    (by
      intro X Y u
      apply Object.Hom.ext
      let v : X.obj.restrict f ⟶ Y.obj.restrict f := (show X.obj ⟶ Y.obj from u).restrict f
      change v ≫ 𝟙 _ = 𝟙 _ ≫ v
      rw [Category.comp_id,Category.id_comp])

end Branch

abbrev Branches (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (S : Site) :=
  Σ D : Cut m, Branch D r S

def collect (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (S : Site) :
    Branches m r S ⥤ Object m r S :=
  CategoryTheory.Sigma.desc (fun D => Branch.inclusion D r S)

theorem collect_components (P : Branches m r S) :
    ((collect m r S).obj P).components = Components.oneAt S.unop P.1 := rfl

theorem index_eq {P Q : Branches m r S} (u : P ⟶ Q) : P.1 = Q.1 := by
  cases u
  rfl

def recover [Nontrivial S.unop] {P Q : Branches m r S}
    (u : (collect m r S).obj P ⟶ (collect m r S).obj Q) : P ⟶ Q := by
  obtain ⟨D,X⟩ := P
  obtain ⟨E,Y⟩ := Q
  have h : D = E := Components.oneAt_unique (R:=S.unop) u.agree
  subst E
  exact CategoryTheory.Sigma.SigmaHom.mk (show X ⟶ Y from u.map)

def collectFull [Nontrivial S.unop] : (collect m r S).FullyFaithful where
  preimage u := recover u
  preimage_map u := by cases u; rfl
  map_preimage {P Q} u := by
    obtain ⟨D,X⟩ := P
    obtain ⟨E,Y⟩ := Q
    have h : D = E := Components.oneAt_unique (R:=S.unop) u.agree
    subst E
    exact Object.Hom.ext rfl

theorem collected_iff (X : Object m r S) :
    (∃ P : Branches m r S, Nonempty ((collect m r S).obj P ⟶ X)) ↔
      ∃ D, X.components = Components.oneAt S.unop D := by
  constructor
  · rintro ⟨P,⟨u⟩⟩
    exact ⟨P.1,u.agree.symm⟩
  rintro ⟨D,h⟩
  let Y : Branch D r S := ⟨X.obj,⟨X,rfl,h⟩⟩
  exact ⟨⟨D,Y⟩,⟨⟨𝟙 X.obj,h.symm⟩⟩⟩

theorem locally_collected (X : Object m r S) :
    ∃ P : Sieve S, P ∈ etaleTopology S ∧ ∀ {T : Site} (f : T ⟶ S), P f →
      ∃ Y : Branches m r T, Nonempty ((collect m r T).obj Y ⟶ X.restrict f) := by
  obtain ⟨P,hP,h⟩ := X.locally_onCut
  refine ⟨P,hP,?_⟩
  intro T f hf
  obtain ⟨D,hD,_⟩ := h f hf
  exact (collected_iff _).mpr ⟨D,hD⟩

instance collect_equivalence [IsDomain S.unop] : (collect m r S).IsEquivalence where
  full := collectFull.full
  faithful := collectFull.faithful
  essSurj := ⟨fun X => by
    obtain ⟨P,⟨u⟩⟩ := (collected_iff X).mpr X.unique_cut.exists
    exact ⟨P,⟨asIso u⟩⟩⟩

def decomposition (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (S : Site) [IsDomain S.unop] :
    Branches m r S ≌ Object m r S :=
  (collect m r S).asEquivalence

theorem decomposition_index [IsDomain S.unop] (X : Object m r S) :
    ((decomposition m r S).inverse.obj X).1 = X.index := by
  let u := (decomposition m r S).counitIso.hom.app X
  exact (((collect m r S).obj _).index_iff _ |>.mpr rfl).symm.trans (Object.no_exchange u)

theorem arrow_lift_iff [IsDomain S.unop] (X Y : Object m r S) (u : X.obj ⟶ Y.obj) :
    (∃! v : X ⟶ Y, v.map = u) ↔ X.index = Y.index := by
  constructor
  · rintro ⟨v,_,_⟩
    have h := index_eq ((decomposition m r S).inverse.map v)
    exact (decomposition_index X).symm.trans (h.trans (decomposition_index Y))
  intro h
  have k := X.at_index.trans ((congrArg (Components.oneAt S.unop) h).trans Y.at_index.symm)
  exact ⟨⟨u,k⟩,rfl,fun v hv => Object.Hom.ext hv⟩

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
