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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.LocalRetraction

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

namespace Retraction

variable {P Q L : Scheme.{0}} (f : P ⟶ Q) (g h c : Q ⟶ P)

theorem formula {U W : P.Opens} {V : Q.Opens} (s : Γ(P, U))
    (k : W ≤ U) (a : W ≤ f ⁻¹ᵁ V) (b : V ≤ g ⁻¹ᵁ U) (d : V ≤ h ⁻¹ᵁ U)
    (e : V ≤ c ⁻¹ᵁ U) (l : L ⟶ P) (t : agrees f g h c l) :
    l.app W (f.appLE V W a (g.appLE U V b s + h.appLE U V d s - c.appLE U V e s)) =
      l.app W (P.presheaf.map (homOfLE k).op s) := by
  rw [map_sub,map_add,map_sub,map_add]
  rcases t with ⟨r,j⟩|⟨r,j⟩
  · rw [left_identity f g s k a b l r,right_identity f h c s a d e l j,
      add_sub_cancel_right]
  · rw [left_identity f h s k a d l r,right_identity f g c s a b e l j,
      add_sub_cancel_left]

theorem eq_by_pieces [AlgebraicGeometry.IsReduced P] {U : P.Opens}
    {s t : Γ(P, U)} (h : ∀ x : P, x ∈ U →
      ∃ (L : Scheme.{0}) (l : L ⟶ P), x ∈ Set.range l ∧ l.app U s = l.app U t) :
    s = t := by
  apply sub_eq_zero.mp
  apply eq_zero_of_basicOpen_eq_bot
  apply le_bot_iff.mp
  intro x hx
  obtain ⟨L,l,⟨y,rfl⟩,e⟩ := h x (P.basicOpen_le _ hx)
  have k : y ∈ l ⁻¹ᵁ P.basicOpen (s-t) := hx
  rw [l.preimage_basicOpen,map_sub,e,sub_self,L.basicOpen_zero] at k
  exact (show False from k).elim

theorem surjective_at [AlgebraicGeometry.IsReduced P] (x : P) (r : Local f x) :
    Function.Surjective (f.stalkMap x) := by
  intro u
  obtain ⟨U,hx,s,rfl⟩ := P.presheaf.exists_germ_eq u
  let V := r.left ⁻¹ᵁ U ⊓ r.right ⁻¹ᵁ U ⊓ r.common ⁻¹ᵁ U
  have b : V ≤ r.left ⁻¹ᵁ U := inf_le_left.trans inf_le_left
  have d : V ≤ r.right ⁻¹ᵁ U := inf_le_left.trans inf_le_right
  have e : V ≤ r.common ⁻¹ᵁ U := inf_le_right
  have hy : f x ∈ V :=
    ⟨⟨show r.left (f x) ∈ U from r.left_x.symm ▸ hx,
      show r.right (f x) ∈ U from r.right_x.symm ▸ hx⟩,
      show r.common (f x) ∈ U from r.common_x.symm ▸ hx⟩
  let W := r.domain ⊓ U ⊓ f ⁻¹ᵁ V
  have hw : x ∈ W := ⟨⟨r.mem,hx⟩,hy⟩
  have a : W ≤ f ⁻¹ᵁ V := inf_le_right
  have k : W ≤ U := inf_le_left.trans inf_le_right
  let t := r.left.appLE U V b s + r.right.appLE U V d s - r.common.appLE U V e s
  have l : f.appLE V W a t = P.presheaf.map (homOfLE k).op s := by
    apply eq_by_pieces
    intro y h
    obtain ⟨L,v,m,j⟩ := r.pieces y h.1.1
    exact ⟨L,v,m,formula f _ _ _ s k a b d e v j⟩
  refine ⟨Q.presheaf.germ V (f x) hy t,?_⟩
  rw [Scheme.Hom.germ_stalkMap_apply]
  have z := congrArg (fun w => P.presheaf.germ W x hw w) l
  change P.presheaf.germ W x hw (P.presheaf.map (homOfLE a).op (f.app V t)) =
    P.presheaf.germ W x hw (P.presheaf.map (homOfLE k).op s) at z
  rw [P.presheaf.germ_res_apply,P.presheaf.germ_res_apply] at z
  exact z

theorem isIso [AlgebraicGeometry.IsReduced P] [AlgebraicGeometry.IsReduced Q]
    [IsProper f] (b : Function.Bijective f) (r : ∀ x, Nonempty (Local f x)) :
    IsIso f := by
  have : SurjectiveOnStalks f := ⟨fun x => surjective_at f x (r x).some⟩
  have : Mono f := SurjectiveOnStalks.mono_of_injective b.1
  have : IsClosedImmersion f := (IsClosedImmersion.iff_isProper_and_mono f).mpr
    ⟨inferInstance,inferInstance⟩
  have : Surjective f := ⟨b.2⟩
  exact isIso_of_isClosedImmersion_of_surjective f

end Retraction

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
