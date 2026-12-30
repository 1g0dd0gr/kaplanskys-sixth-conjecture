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

public import LeanK6.Rigidity.Cohomology.Sphere.EndpointRoutes
public import LeanK6.Rigidity.Cohomology.Sphere.SpecialOrbit
public import LeanK6.Rigidity.FramedBraids.Lifts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Equivariant maps push endpoint-labelled routes, preserving the
right-action path-composition law as well as the labels themselves. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Endpoint
open scoped unitInterval
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false

variable {P X Y : Type} [Group P] [TopologicalSpace X] [TopologicalSpace Y]
  (A : Action P X) (B : Action P Y) (f : C(X,Y)) (e : ∀g x, f (A.move g x) = B.move g (f x)) (x : X)

def pushRoute (a : A.Routes x) : B.Routes (f x) :=
  ⟨a.1,castTo (e a.1 x).symm (a.2.map f)⟩

theorem pushRoute_mk (g : P) (a : Path x (A.move g x)) :
    pushRoute A B f e x ⟨g,Quotient.mk _ a⟩ =
      ⟨g,Quotient.mk _ ((a.map f.continuous).cast rfl (e g x).symm)⟩ := by
  change (⟨g,castTo (e g x).symm (Quotient.mk _ (a.map f.continuous))⟩ :
    B.Routes (f x)) = _
  rw [castTo_mk]

theorem pushRoute_mul (a b : A.Routes x) :
    pushRoute A B f e x (A.routeMul x a b) =
      B.routeMul (f x) (pushRoute A B f e x a) (pushRoute A B f e x b) := by
  rcases a with ⟨g,a⟩
  rcases b with ⟨h,b⟩
  induction a,b using Quotient.inductionOn₂
  rename_i a b
  rw [Action.routeMul_mk,pushRoute_mk,pushRoute_mk,pushRoute_mk,Action.routeMul_mk]
  apply congrArg (fun c : Path (f x) (B.move (g*h) (f x)) =>
    (⟨g*h,Quotient.mk _ c⟩ : B.Routes (f x)))
  apply Path.ext
  funext t
  simp only [Path.cast_coe,Path.map_coe,Function.comp_apply,Path.trans_apply]
  split
  · rfl
  · exact e h _

theorem pushRoute_surjective
    (hits : ∀ (g : P) (b : Path (f x) (B.move g (f x))),
      ∃ a : Path x (A.move g x), ((a.map f.continuous).cast rfl (e g x).symm).Homotopic b) :
    Function.Surjective (pushRoute A B f e x) := by
  rintro ⟨g,b⟩
  obtain ⟨b,rfl⟩ := Quotient.exists_rep b
  obtain ⟨a,h⟩ := hits g b
  refine ⟨⟨g,Quotient.mk _ a⟩,?_⟩
  rw [pushRoute_mk,Quotient.sound h]

section Deck
variable {Z : Type} [TopologicalSpace Z] {q : X → Z}

def ofDeck (D : Deck q P) : Action P X := ⟨D.move,D.mul,D.one⟩

theorem close_inverse_mul [Finite P] [T2Space X] (D : Deck q P)
    (g h : FundamentalGroup Z (q x)) :
    (closeEquiv D x).symm (g*h) =
      (ofDeck D).routeMul x ((closeEquiv D x).symm g) ((closeEquiv D x).symm h) := by
  apply (closeEquiv D x).injective
  rw [Equiv.apply_symm_apply]
  change g*h = close D x (Route.mul D x ((closeEquiv D x).symm g) ((closeEquiv D x).symm h))
  rw [close_mul]
  exact (congrArg₂ (·*·) ((closeEquiv D x).apply_symm_apply g) ((closeEquiv D x).apply_symm_apply h)).symm

end Deck
end LeanK6.PeriodMaps.Sphere.Geo.Endpoint
end


/-! Equivariant affine framed paths map to the fundamental group of the
smooth diagonal sphere model through endpoint-labelled lifts. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Special
open Endpoint
open LeanK6.PeriodMaps.Sphere.ColoredDisk
set_option maxHeartbeats 1200000
set_option maxRecDepth 4400
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false

section AnyDeck
variable {J : Type} [Fintype J] [DecidableEq J] (P : Subgroup (Equiv.Perm J))
  {X Z F : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Z]
  [TopologicalSpace F] [T2Space F] {q : X → Z}
  (D : Deck q P) (A : Action P F) (f : C(X,F))
  (e : ∀g x, f (D.move g x) = A.move g (f x))
  (x : X) (y : SL J)

def pushDeck :
    FundamentalGroup Z (q x) →*
      FundamentalGroup (sphereAction P A).Space ((sphereAction P A).project (f x,y)) := by
  let E := endpoint P A (f x) y
  let C := closeEquiv D x
  let run (g : FundamentalGroup Z (q x)) : FundamentalGroup (sphereAction P A).Space
      ((sphereAction P A).project (f x,y)) :=
    E.symm (pushRoute (ofDeck D) A f e x (C.symm g))
  have m (g h) : run (g*h) = run g * run h := by
    dsimp only [run,C]
    rw [close_inverse_mul,pushRoute_mul]
    exact map_mul E.symm _ _
  refine { toFun := run, map_one' := ?_, map_mul' := m }
  have a := (m 1 1).symm
  rw [one_mul] at a
  exact mul_left_cancel (a.trans (mul_one _).symm)

theorem pushDeck_on_close (a : Routes D x) :
    endpoint P A (f x) y (pushDeck P D A f e x y (close D x a)) =
      pushRoute (ofDeck D) A f e x a := by
  let E := endpoint P A (f x) y
  let C := closeEquiv D x
  change E (E.symm (pushRoute (ofDeck D) A f e x (C.symm (C a)))) = _
  rw [E.apply_symm_apply,C.symm_apply_apply]

theorem pushDeck_surjective
    (hits : ∀ (g : P) (b : Path (f x) (A.move g (f x))),
      ∃ a : Path x (D.move g x), ((a.map f.continuous).cast rfl (e g x).symm).Homotopic b) :
    Function.Surjective (pushDeck P D A f e x y) :=
  (endpoint P A (f x) y).symm.surjective.comp
    ((pushRoute_surjective (ofDeck D) A f e x hits).comp (closeEquiv D x).symm.surjective)

end AnyDeck

section Framed
variable {α : Type*} (p : List α) {F : Type} [TopologicalSpace F] [T2Space F]
  (A : Action (young p.get) F) (u : C(FramedLifts.Ordered p.length,F))
  (h : ∀g x, u (FramedLifts.relabel g.val x) = A.move g (u x))
  (y : SL (Fin p.length))

abbrev affineSource (p : List α) : FramedLifts.Ordered p.length := FramedLifts.startPoint p.length

def affine_push :
    FramedLifts.Γ p →* FundamentalGroup
      (sphereAction (young p.get) A).Space
      ((sphereAction (young p.get) A).project (u (affineSource p),y)) :=
  pushDeck (young p.get) (FramedLifts.deck p) A u h (affineSource p) y

theorem affine_push_tracks (g : young p.get)
    (a : Path (affineSource p) (FramedLifts.relabel g.val (affineSource p))) :
    endpoint (young p.get) A (u (affineSource p)) y
      (affine_push p A u h y (close (FramedLifts.deck p) (affineSource p) ⟨g,Quotient.mk _ a⟩)) =
      ⟨g,Quotient.mk _ ((a.map u.continuous).cast rfl (h g (affineSource p)).symm)⟩ := by
  rw [affine_push,pushDeck_on_close]
  exact pushRoute_mk (ofDeck (FramedLifts.deck p)) A u h (affineSource p) g a

theorem affine_push_surjective
    (hits : ∀ (g : young p.get)
      (b : Path (u (affineSource p)) (A.move g (u (affineSource p)))),
      ∃ a : Path (affineSource p) (FramedLifts.relabel g.val (affineSource p)),
        ((a.map u.continuous).cast rfl (h g (affineSource p)).symm).Homotopic b) :
    Function.Surjective (affine_push p A u h y) :=
  pushDeck_surjective (young p.get) (FramedLifts.deck p) A u h (affineSource p) y hits

end Framed
end LeanK6.PeriodMaps.Sphere.Geo.Special
end
