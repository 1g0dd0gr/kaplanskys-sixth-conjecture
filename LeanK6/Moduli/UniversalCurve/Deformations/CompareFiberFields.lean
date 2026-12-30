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

public import LeanK6.Moduli.UniversalCurve.Deformations.CompareFiberBaseChange

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 175000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootRatios.CompareFiber
open scoped Classical
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {S T U X Y Z : Scheme.{u}}

def Fields (q : Y ⟶ S) (f : X ⟶ Y) : Prop :=
  ∀ (K : Type u) [Field K] (k : Spec (CommRingCat.of K) ⟶ S), Test q f k

variable {p : X ⟶ S} {q : Y ⟶ S} {f : X ⟶ Y} {t : T ⟶ S}

theorem Test.pull (h : Test q f t) (u : U ⟶ T) : Test q f (u ≫ t) := by
  intro Z a b e
  exact h a (b ≫ u) (e.trans (Category.assoc ..).symm)

theorem Fields.target (h : Fields q f) (i : U ⟶ S) (g : T ⟶ Y) (q' : T ⟶ U)
    (e : q' ≫ i = g ≫ q) : Fields q' (pullback.snd f g) := by
  intro K _ k Z a b w
  obtain ⟨x,hx,hu⟩ := h K (k ≫ i) (a ≫ g) b (by
    rw [Category.assoc,← e,← Category.assoc,w,Category.assoc])
  refine ⟨pullback.lift x a hx,pullback.lift_snd ..,fun z hz => ?_⟩
  change z ≫ pullback.snd f g = a at hz
  apply pullback.hom_ext
  · rw [pullback.lift_fst]
    apply hu
    rw [Category.assoc,pullback.condition,← Category.assoc,hz]
  rw [pullback.lift_snd,hz]

theorem Fields.source (h : Fields q f) (i : T ⟶ X) [IsIso i] : Fields q (i ≫ f) := by
  intro K _ k Z a b w
  obtain ⟨x,hx,hu⟩ := h K k a b w
  refine ⟨x ≫ inv i,?_,fun z hz => ?_⟩
  · change (x ≫ inv i) ≫ i ≫ f = a
    rw [Category.assoc,IsIso.inv_hom_id_assoc,hx]
  apply (cancel_mono i).mp
  rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]
  apply hu
  rw [Category.assoc]
  exact hz

theorem fields_of_fibers (e : f ≫ q = p) (h : ∀ s : S, IsIso (fiberMap p q f e s)) :
    Fields q f := by
  intro K _ k
  rw [← Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K S k]
  exact Test.pull ((baseChange_iff p q f e _).mp (h _)) _

theorem injective_of_fibers (e : f ≫ q = p) (h : ∀ s : S, IsIso (fiberMap p q f e s)) :
    Function.Injective f := by
  intro x y a
  have b : p x = p y := by rw [← e,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,a]
  obtain ⟨u,hu⟩ : ∃ u : p.fiber (p x), p.fiberι (p x) u = x := ⟨p.asFiber x,p.fiberι_asFiber x⟩
  obtain ⟨v,hv⟩ : ∃ v : p.fiber (p x), p.fiberι (p x) v = y :=
    (p.range_fiberι (p x)).ge b.symm
  have h₁ (w : p.fiber (p x)) :
      q.fiberι (p x) (fiberMap p q f e (p x) w) = f (p.fiberι (p x) w) :=
    congrArg (fun g : p.fiber (p x) ⟶ Y => g w) (baseChange_fst p q f e _)
  have k : u = v := by
    have : IsIso (fiberMap p q f e (p x)) := h _
    apply (fiberMap p q f e (p x)).isEmbedding.injective
    apply (q.fiberι (p x)).isEmbedding.injective
    rw [h₁,h₁,hu,hv,a]
  exact hu.symm.trans ((congrArg _ k).trans hv)

end LeanK6.Divisibility.RootRatios.CompareFiber
end
