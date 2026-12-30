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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Valuations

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

variable {X : Space.{u,v}} {ι : Type} {c : ι → Diagonal X}
    {K : Type} [Field K] [Algebra ℂ K]

theorem Space.Separated.finite (h : X.Separated) (D : Diagonal X) :
    FiniteDiagonal D.s D.t := by
  apply finiteDiagonal_iff_valuativeDiagonal.mpr
  intro L _ _ _ O hc r hs ht
  let := integralAlgebra O hc
  let := integralTower O hc
  obtain ⟨x,hx⟩ := (Affine.generic_iff O _).mpr hs
  obtain ⟨y,hy⟩ := (Affine.generic_iff O _).mpr ht
  let a := D.a.base (fieldMap O) x
  let b := D.a.base (fieldMap O) y
  let u := D.decode r hx.symm hy.symm
  obtain ⟨v,hv⟩ := (h L O (D.a.obj x) (D.a.obj y)).surjective (a ≫ u ≫ inv b)
  have eq : Affine.generic O (D.encode v) = r := by
    rw [Affine.generic,D.push_encode]
    change D.encode (inv a ≫ (X.pull (fieldMap O)).map v ≫ b) = r
    rw [hv,Category.assoc,IsIso.inv_hom_id_assoc,Category.assoc,IsIso.inv_hom_id,Category.comp_id]
    exact D.encode_decode _ _ _
  exact (Affine.generic_iff O _).mp ⟨_,eq⟩

namespace Diagonal

variable (D : Diagonal X) (O : ValuationSubring K) [Algebra ℂ O] [IsScalarTower ℂ O K]
    (x y : D.U.Pt O)

theorem encode_injective {S : Type} [CommRing S] [Algebra ℂ S] {a b : D.U.Pt S} :
    Function.Injective (D.encode (x := a) (y := b)) :=
  fun _ _ h => D.equiv.injective (Subtype.ext h)

theorem map_bijective (h : FiniteDiagonal D.s D.t) :
    Function.Bijective ((X.pull (fieldMap O)).map (X := D.a.obj x) (Y := D.a.obj y)) := by
  let a := D.a.base (fieldMap O) x
  let b := D.a.base (fieldMap O) y
  constructor
  · intro u v e
    apply D.encode_injective
    apply Affine.generic_injective O
    unfold Affine.generic
    rw [D.push_encode,D.push_encode]
    exact congrArg (fun w => D.encode (inv a ≫ w ≫ b)) e
  · intro v
    let t := inv a ≫ v ≫ b
    obtain ⟨r,⟨hs,ht,hr⟩,_⟩ := h.extension K O x y (D.encode t) (D.start t) (D.stop t)
    refine ⟨D.decode r hs ht,?_⟩
    have e : inv a ≫ (X.pull (fieldMap O)).map (D.decode r hs ht) ≫ b = t := by
      apply D.encode_injective
      rw [← D.push_encode,D.encode_decode]
      exact hr
    exact (cancel_mono b).mp ((cancel_epi (inv a)).mp e)

end Diagonal


theorem bijective_conjugate {A B : Type u} [Groupoid.{v} A] [Groupoid.{v} B]
    (F : A ⥤ B) {a b x y : A} (u : a ⟶ x) (v : b ⟶ y)
    (h : Function.Bijective (F.map (X := a) (Y := b))) :
    Function.Bijective (F.map (X := x) (Y := y)) := by
  constructor
  · intro f g e
    apply (cancel_epi u).mp
    apply (cancel_mono (inv v)).mp
    apply h.injective
    rw [F.map_comp,F.map_comp,F.map_comp,F.map_comp,e]
  · intro f
    obtain ⟨g,hg⟩ := h.surjective (F.map u ≫ f ≫ inv (F.map v))
    refine ⟨inv u ≫ g ≫ v,?_⟩
    rw [F.map_comp,F.map_comp,hg,F.map_inv,Category.assoc,IsIso.inv_hom_id_assoc,
      Category.assoc,IsIso.inv_hom_id,Category.comp_id]

theorem IntegralLifts.separated (a : IntegralLifts c) (δ : Distinct c)
    (h : ∀ i, FiniteDiagonal (c i).s (c i).t) : X.Separated := by
  intro L _ _ _ O _ _ x y
  obtain ⟨i,p,⟨u⟩⟩ := a L O x
  obtain ⟨j,q,⟨v⟩⟩ := a L O y
  by_cases e : i = j
  · subst j
    exact bijective_conjugate _ u v ((c i).map_bijective O p q (h i))
  · let F := X.pull (fieldMap O)
    have no (p' : F.obj x ⟶ F.obj y) : False :=
      e (δ L i j (Affine.generic O p) (Affine.generic O q)
        (inv ((c i).a.base (fieldMap O) p) ≫ F.map u ≫ p' ≫
          inv (F.map v) ≫ (c j).a.base (fieldMap O) q))
    exact ⟨fun f _ _ => (no (F.map f)).elim,fun f => (no f).elim⟩


end LeanK6.Divisibility.Algebraic.Fibered
end
