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

public import LeanK6.Moduli.Stacks.DisjointUnions.Split

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Orbifold.Coproduct

open CategoryTheory
open CategoryTheory.Sigma

variable {ι : Type} (A : ι → Atlas) {i j : ι}

abbrev summand (i : ι) : (A i).Orb ⥤ Paths A :=
  CategoryTheory.Sigma.incl (C := fun k => (A k).Orb) i

theorem split_embed {x y : (A i).Orb} (p : x ⟶ y) :
    (split A).map ((embed A i).map p) = (summand A i).map p := by
  refine (A i).induction (fun {_ _} q =>
      (split A).map ((embed A i).map q) = (summand A i).map q) ?_ ?_ ?_ p
  · intro u v q
    rw [(inclusion A i).map_segment]
    exact split_segment A q
  · intro u v f
    rw [(inclusion A i).map_jump]
    exact split_jump A f
  · intro u v w p q hp hq
    rw [Functor.map_comp,Functor.map_comp,Functor.map_comp,hp,hq]

theorem split_join {x y : Paths A} (p : x ⟶ y) :
    (split A).map ((join A).map p) = p := by
  cases p with
  | mk f => exact split_embed A f

theorem join_split {x y : (atlas A).Orb} (p : x ⟶ y) :
    (join A).map ((split A).map p) = p := by
  refine (atlas A).induction (fun {_ _} q =>
      (join A).map ((split A).map q) = q) ?_ ?_ ?_ p
  · rintro ⟨i,u⟩ ⟨j,v⟩ q
    obtain rfl := path_tag A (x := u) (y := v) q
    obtain ⟨r,rfl⟩ := path_lift A (x := u) (y := v) q
    rw [split_segment]
    exact (inclusion A i).map_segment r
  · intro u v f
    cases f with
    | @mk i u v f =>
      rw [show (SigmaHom.mk (i := i) (C := fun k => (A k).Obj) f) =
        (inclusion A i).base.map f from rfl,split_jump]
      exact (inclusion A i).map_jump f
  · intro u v w p q hp hq
    rw [Functor.map_comp,Functor.map_comp,hp,hq]

def unitIso : 𝟭 (Paths A) ≅ join A ⋙ split A :=
  NatIso.ofComponents (fun x => Iso.refl x) (by
    intro x y p
    change p ≫ 𝟙 y = 𝟙 x ≫ (split A).map ((join A).map p)
    rw [split_join,Category.comp_id,Category.id_comp])

def counitIso : split A ⋙ join A ≅ 𝟭 (atlas A).Orb :=
  NatIso.ofComponents (fun x => Iso.refl x) (by
    intro x y p
    change (join A).map ((split A).map p) ≫ 𝟙 y = 𝟙 x ≫ p
    rw [join_split]
    exact (Category.comp_id p).trans (Category.id_comp p).symm)

def equivalence : Paths A ≌ (atlas A).Orb :=
  CategoryTheory.Equivalence.mk' (join A) (split A) (unitIso A) (counitIso A)
    (fun x => by
      change (join A).map (𝟙 x) ≫ 𝟙 ((join A).obj x) = 𝟙 _
      rw [(join A).map_id,Category.id_comp])

instance embedFull (i : ι) : (embed A i).Full :=
  inferInstanceAs ((summand A i) ⋙ (equivalence A).functor).Full

instance embedFaithful (i : ι) : (embed A i).Faithful :=
  inferInstanceAs ((summand A i) ⋙ (equivalence A).functor).Faithful

def fullyFaithful (i : ι) : (embed A i).FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful _

theorem same_index {x : (A i).Orb} {y : (A j).Orb}
    (p : (embed A i).obj x ⟶ (embed A j).obj y) : i = j := by
  have q : (summand A i).obj x ⟶ (summand A j).obj y := (split A).map p
  cases q
  rfl

theorem no_path (h : i ≠ j) (x : (A i).Orb) (y : (A j).Orb) :
    IsEmpty ((embed A i).obj x ⟶ (embed A j).obj y) :=
  ⟨fun p => h (same_index A p)⟩

theorem all_objects (x : (atlas A).Orb) :
    ∃ i, ∃ y : (A i).Orb, (embed A i).obj y = x :=
  ⟨((split A).obj x).1,((split A).obj x).2,rfl⟩

theorem all_paths {x y : (atlas A).Orb} (p : x ⟶ y) :
    ∃ i, ∃ a b : (A i).Orb, ∃ q : a ⟶ b, HEq ((embed A i).map q) p := by
  obtain ⟨i,x,rfl⟩ := all_objects A x
  obtain ⟨j,y,rfl⟩ := all_objects A y
  obtain rfl := same_index A p
  exact ⟨i,x,y,(embed A i).preimage p,heq_of_eq ((embed A i).map_preimage p)⟩

end LeanK6.Divisibility.Orbifold.Coproduct
end
