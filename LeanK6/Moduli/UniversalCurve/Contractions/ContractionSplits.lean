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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionSpans
public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionBranch
public import LeanK6.Moduli.UniversalCurve.StableFamilies.TestLines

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

def Normalized (G : TreeAtlas p s) (F : TestLines p t m) : Prop :=
  ∀ D : Distance m,
    ∃ J : Projected p s (spec K), G.allowed J ∧
      ∃ L : Patch.Parameters J.read.patch J.pole D,
        (∀ z : PLine K, ∃ u : L.Point,
          J.read.projection (L.includePoint u) = F.point D z ∧ L.position u = z) ∧
        ∀ E, ¬ Set.range (F.map E).left ⊆ Set.range (F.map D).left →
          ∃ N : Patch.Branch J.read.patch J.pole,
            ∀ z : PLine K, ∃ v : N.Point, J.read.projection (N.includePoint v) = F.point E z

theorem Normalized.splits (h : G.Normalized F) : F.Splits G.geometric.system := by
  constructor
  · intro D z
    obtain ⟨J,hJ,L,e,_⟩ := h D
    obtain ⟨u,r,k⟩ := e z
    obtain ⟨x,w,a,b⟩ := G.coordinate hJ L u
    rw [r] at a
    exact ⟨x,w,a,b.trans k⟩
  intro D E g
  obtain ⟨J,hJ,L,_,e⟩ := h D
  obtain ⟨N,k⟩ := e E g
  obtain ⟨y,hy⟩ := N.normalized L.admissible
  refine ⟨y,?_⟩
  intro z
  obtain ⟨v,hv⟩ := k z
  have a := G.sample hJ (N.includePoint v) L.admissible
  rw [hv] at a
  exact ⟨_,_,a,hy v⟩

end TreeAtlas

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
