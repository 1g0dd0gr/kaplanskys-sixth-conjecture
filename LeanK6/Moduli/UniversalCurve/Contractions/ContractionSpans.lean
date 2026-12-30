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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionPosition
public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionGeometric
public import LeanK6.Moduli.UniversalCurve.CoverCohomology.Atlas
public import LeanK6.Moduli.UniversalCurve.StableFamilies.ReadCriterion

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

variable (G : TreeAtlas p s)

theorem sample {D : Distance m} {J : Projected p s (spec K)}
    (h : G.allowed J) (u : J.read.Point) (k : J.read.patch.admissible D J.pole) :
    G.geometric.system.allows (J.read.projection u)
      (J.read.patch.axis k) (J.read.value k u) := by
  refine ⟨spec K,J.read,𝟙 _,u,k,⟨J,h,rfl⟩,?_,rfl,rfl⟩
  rw [send,CategoryTheory.Functor.map_id,Category.id_comp]

theorem coordinate {D : Distance m} {J : Projected p s (spec K)}
    (h : G.allowed J) (L : Patch.Parameters J.read.patch J.pole D) (u : L.Point) :
    ∃ (x : Axis K D) (w : Homogeneous K),
      G.geometric.system.allows (J.read.projection (L.includePoint u)) x w ∧
      PLine.mk w = L.position u :=
  ⟨_,_,G.sample h (L.includePoint u) L.admissible,L.normalized u⟩

def Parametrized (F : PresentedFiber p t d) : Prop :=
  ∀ V : Components.Vtx d,
    ∃ J : Projected p s (spec K), G.allowed J ∧
      ∃ L : Patch.Parameters J.read.patch J.pole (Classification.anchor d V),
        ∀ z : PLine K, ∃ u : L.Point,
          J.read.projection (L.includePoint u) = F.point V z ∧ L.position u = z

variable {G}

theorem Parametrized.spans {F : PresentedFiber p t d} (h : G.Parametrized F) :
    Classification.Spans G.geometric.system F := by
  intro V z
  obtain ⟨J,hJ,L,e⟩ := h V
  obtain ⟨u,r,k⟩ := e z
  obtain ⟨x,w,a,b⟩ := G.coordinate hJ L u
  rw [r] at a
  exact ⟨x,w,a,b.trans k⟩

end TreeAtlas

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
