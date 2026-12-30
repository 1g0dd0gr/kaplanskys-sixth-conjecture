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

public import Mathlib.AlgebraicGeometry.Fiber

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

def baseChange (p : X ⟶ S) (q : Y ⟶ S) (f : X ⟶ Y) (e : f ≫ q = p) (t : T ⟶ S) :
    pullback p t ⟶ pullback q t :=
  pullback.map p t q t f (𝟙 T) (𝟙 S) (by simp [e]) (by simp)

abbrev fiberMap (p : X ⟶ S) (q : Y ⟶ S) (f : X ⟶ Y) (e : f ≫ q = p) (s : S) :
    p.fiber s ⟶ q.fiber s := baseChange p q f e (S.fromSpecResidueField s)

variable (p : X ⟶ S) (q : Y ⟶ S) (f : X ⟶ Y) (e : f ≫ q = p) (t : T ⟶ S)

@[reassoc]
theorem baseChange_fst :
    baseChange p q f e t ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f := by
  simp [baseChange]

@[reassoc]
theorem baseChange_snd :
    baseChange p q f e t ≫ pullback.snd _ _ = pullback.snd _ _ := by
  simp [baseChange]

def Test (q : Y ⟶ S) (f : X ⟶ Y) (t : T ⟶ S) : Prop :=
  ∀ ⦃Z : Scheme.{u}⦄ (a : Z ⟶ Y) (b : Z ⟶ T), a ≫ q = b ≫ t →
    ∃! x : Z ⟶ X, x ≫ f = a

include e in
theorem square_iff {P Q : Scheme.{u}} {i : P ⟶ X} {j : P ⟶ T}
    {k : Q ⟶ Y} {l : Q ⟶ T} (x : IsPullback i j p t) (y : IsPullback k l q t)
    (g : P ⟶ Q) (a : g ≫ k = i ≫ f) (b : g ≫ l = j) :
    IsIso g ↔ Test q f t := by
  constructor
  · intro h Z v w hw
    let u := y.lift v w hw
    refine ⟨u ≫ inv g ≫ i,?_,fun z hz => ?_⟩
    · change (u ≫ inv g ≫ i) ≫ f = v
      rw [Category.assoc,Category.assoc,← a,IsIso.inv_hom_id_assoc]
      exact y.lift_fst _ _ _
    change z ≫ f = v at hz
    have h' : z ≫ p = w ≫ t := by rw [← e,← Category.assoc,hz,hw]
    let d := x.lift z w h'
    have h₁ : d ≫ g = u := by
      apply y.hom_ext
      · rw [Category.assoc,a,← Category.assoc,show d ≫ i = z from x.lift_fst ..,hz]
        exact (y.lift_fst ..).symm
      · rw [Category.assoc,b]
        exact (x.lift_snd ..).trans (y.lift_snd ..).symm
    rw [← h₁,Category.assoc,IsIso.hom_inv_id_assoc]
    exact (x.lift_fst ..).symm
  intro h
  apply isIso_of_yoneda_map_bijective
  intro Z
  rw [Function.bijective_iff_existsUnique]
  intro u
  obtain ⟨d,hd,hu⟩ := h (u ≫ k) (u ≫ l) (by rw [Category.assoc,y.w,Category.assoc])
  have w : d ≫ p = (u ≫ l) ≫ t := by rw [← e,← Category.assoc,hd,Category.assoc,y.w,Category.assoc]
  refine ⟨x.lift d _ w,y.hom_ext ?_ ?_,fun v hv => x.hom_ext ?_ ?_⟩
  · rw [Category.assoc,a,← Category.assoc,x.lift_fst,hd]
  · rw [Category.assoc,b,x.lift_snd]
  · rw [x.lift_fst]
    change v ≫ g = u at hv
    apply hu
    rw [Category.assoc,← a,← Category.assoc,hv]
  · change v ≫ g = u at hv
    rw [x.lift_snd,← b,← Category.assoc,hv]

theorem baseChange_iff : IsIso (baseChange p q f e t) ↔ Test q f t :=
  square_iff p q f e t (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)
    _ (baseChange_fst ..) (baseChange_snd ..)

end LeanK6.Divisibility.RootRatios.CompareFiber
end
