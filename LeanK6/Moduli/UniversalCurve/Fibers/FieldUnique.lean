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

public import LeanK6.Moduli.UniversalCurve.Fibers.FieldClassification
public import LeanK6.Moduli.UniversalCurve.Components.ProjectionFamily
public import LeanK6.Moduli.UniversalCurve.Components.ProjectionTheorem

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

open Universal AlgebraicGeometry

variable {A : SchemeOver} {m : ℕ} {K : Type} [Field K] [Algebra ℂ K] {hm : 2 ≤ m}
variable {p : A ⟶ space (spec K)} {s : Option (Fin m) → (space (spec K) ⟶ A)}

theorem RationalTree.sections (G : RationalTree hm p s) (i : Option (Fin m)) :
    s i ≫ p = 𝟙 _ := by
  rw [(G.marked i (G.tree.platform hm i) (G.marks i)).mpr ⟨rfl,rfl⟩,Category.assoc,
    G.over,Geometry.constant_base]

theorem StableFamily.markings_injective (H : StableFamily hm p s) : Function.Injective s := by
  intro i j e
  by_contra h
  have l := H.separate i j h
  rw [e,Set.disjoint_left] at l
  exact l (Set.mem_range_self (IsLocalRing.closedPoint K)) (Set.mem_range_self _)

variable [IsAlgClosed K]

theorem RationalTree.model_unique (G : RationalTree hm p s) (h : Function.Injective s) :
    ∃! z : (space (spec K) ⟶ M m) × (A ⟶ C m),
      IsPullback p z.2 z.1 (Models.projection hm) ∧
      ∀ i, s i ≫ z.2 = z.1 ≫ Models.marking hm i := by
  obtain ⟨x,f,u,k⟩ := G.model h
  refine ⟨(x,f),⟨u,k⟩,?_⟩
  rintro ⟨y,g⟩ ⟨v,l⟩
  obtain ⟨a,b⟩ := ProjectionUnique.unique_family hm (projection_unique hm) G.sections y g v l x f u k
  exact Prod.ext a b

theorem StableFamily.field_tree (H : StableFamily hm p s) : Nonempty (RationalTree hm p s) := by
  obtain ⟨G⟩ := H.fibers K (𝟙 _)
  let t := 𝟙 (space (spec K))
  refine ⟨G.move (asIso (Change.original p t)) ?_ ?_⟩
  · exact (Change.square p t).trans (Category.comp_id _)
  · intro i
    exact (Change.mark_total H.sections t i).trans (Category.id_comp _)

theorem stable_iff_tree :
    StableFamily hm p s ↔ Function.Injective s ∧ Nonempty (RationalTree hm p s) := by
  constructor
  · exact fun H => ⟨H.markings_injective,H.field_tree⟩
  rintro ⟨h,⟨G⟩⟩
  obtain ⟨x,f,u,k⟩ := G.model h
  exact StableFamily.of_cartesian hm G.sections x f u k

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
