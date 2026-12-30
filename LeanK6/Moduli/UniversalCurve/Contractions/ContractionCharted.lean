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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionSplits
public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionOnto

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered

namespace Contraction

open Models Universal

variable {A B : SchemeOver} {m : ℕ} {p : A ⟶ B} {s : Option (Fin m) → (B ⟶ A)}
variable {K : Type} [Field K] [Algebra ℂ K]
variable {t : space (spec K) ⟶ B} {d : Data m K}
namespace TreeAtlas

variable {G : TreeAtlas p s} {F : TestLines p t m}

def Charted (G : TreeAtlas p s) (F : TestLines p t m) : Prop :=
  ∀ D : Distance m,
    ∃ J : Projected p s (spec K), G.allowed J ∧
      ∃ L : Patch.Parameters J.read.patch J.pole D,
        (∀ u : L.Point, J.read.projection (L.includePoint u) = F.point D (L.position u)) ∧
        ∀ E, ¬ Set.range (F.map E).left ⊆ Set.range (F.map D).left →
          ∃ (N : Patch.Branch J.read.patch J.pole)
            (Y : Patch.OpenCoordinates N.component),
            ∀ v : N.Point, J.read.projection (N.includePoint v) = F.point E (Y.position v)

theorem Charted.normalized (h : G.Charted F) : G.Normalized F := by
  intro D
  obtain ⟨J,hJ,L,e,k⟩ := h D
  refine ⟨J,hJ,L,?_,?_⟩
  · intro z
    obtain ⟨w,rfl⟩ := L.position_surjective z
    exact ⟨w,e w,rfl⟩
  intro E f
  obtain ⟨N,Y,l⟩ := k E f
  refine ⟨N,?_⟩
  intro z
  obtain ⟨w,rfl⟩ := Y.position_surjective z
  exact ⟨w,l w⟩

theorem Charted.splits (h : G.Charted F) : F.Splits G.geometric.system :=
  h.normalized.splits

end TreeAtlas

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
