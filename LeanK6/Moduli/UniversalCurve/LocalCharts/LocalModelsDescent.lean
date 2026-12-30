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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.LocalModelsLifts
public import LeanK6.Moduli.UniversalCurve.StableFamilies.StableFamily

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 110000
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

namespace LocalModels

variable {m : ℕ} {hm : 2 ≤ m} {p : A ⟶ B} {s : Option (Fin m) → (B ⟶ A)}
variable {E F : SchemeOver} {u : D ⟶ B} {v : E ⟶ B}

theorem Agreement.cartesian {x : B ⟶ M m} {f : A ⟶ C m}
    (e : Agreement hm p s x f) (h : Covered hm p s) :
    IsPullback p f x (Models.projection hm) := by
  let l := fun t : PullbackCone x (Models.projection hm) =>
    e.global_lift t.fst t.snd t.condition h
  exact IsPullback.of_isLimit (PullbackCone.IsLimit.mk (e.square h)
    (fun t => (l t).choose) (fun t => (l t).choose_spec.1.1) (fun t => (l t).choose_spec.1.2)
    (fun t a b c => (l t).choose_spec.2 a ⟨b,c⟩))

theorem Covered.sections (h : Covered hm p s) (i : Option (Fin m)) : s i ≫ p = 𝟙 B := by
  apply LocalModels.ext (show sieve hm p s ∈ topology B from h)
  intro D u l
  let c := chosen u l
  rw [← Category.assoc,← c.label,Category.assoc,← c.cart.w,← Category.assoc,c.sec,
    Category.id_comp,Category.comp_id]

theorem Covered.classify (h : Covered hm p s) (rigid : ProjectionUnique hm) :
    ∃! r : (B ⟶ M m) × (A ⟶ C m), IsPullback p r.2 r.1 (Models.projection hm) ∧
      ∀ i, s i ≫ r.2 = r.1 ≫ Models.marking hm i := by
  obtain ⟨x,a⟩ := global_base rigid h
  obtain ⟨f,b⟩ := global_total rigid h
  have e : Agreement hm p s x f := ⟨a,b⟩
  refine ⟨⟨x,f⟩,⟨e.cartesian h,e.marked h⟩,?_⟩
  rintro ⟨x',f'⟩ ⟨u,k⟩
  obtain ⟨c,d⟩ := ProjectionUnique.unique_family hm rigid h.sections x' f' u k
    x f (e.cartesian h) (e.marked h)
  exact Prod.ext c d

theorem Covered.stable (h : Covered hm p s) (rigid : ProjectionUnique hm) : StableFamily hm p s := by
  obtain ⟨⟨x,f⟩,⟨u,k⟩,_⟩ := h.classify rigid
  exact StableFamily.of_cartesian hm h.sections x f u k

end LocalModels

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
