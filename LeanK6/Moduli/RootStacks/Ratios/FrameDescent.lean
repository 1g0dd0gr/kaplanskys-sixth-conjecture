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

public import LeanK6.Moduli.RootStacks.Ratios.FrameOf

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 50000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}


namespace Line.LineBundleRootData
open Clutching

variable [Fact (2 ≤ m)] [NeZero r] (Z : LineBundleRootData m r S)

theorem identity (f : T ⟶ S) (h : domain Z f) :
    change Z f h (𝟙 T) = 𝟙 (payload Z f h) := by
  apply Framed.hom_ext
  intro k
  change scale (Z.right.change f h.2 (𝟙 T)) k = 1
  rw [Z.right.self,scale_id]

theorem cocycle (f : T ⟶ S) (h : domain Z f) (g : U ⟶ T) (l : V ⟶ U) :
    Framed.res l (change Z f h g) ≫ change Z (g ≫ f) ((domain Z).downward_closed h g) l =
      change Z f h (l ≫ g) := by
  apply Framed.hom_ext
  intro k
  exact congrArg (fun p => scale p k) (Z.right.cocycle f h.2 g l)

def normalized : Sieve S where
  arrows := fun {_} f => ∃ h : domain Z f, Nonempty (Clutching.Normal (payload Z f h))
  downward_closed := by
    rintro T U f ⟨h,⟨a⟩⟩ g
    exact ⟨(domain Z).downward_closed h g,⟨(a.pull g).adjust (change Z f h g)⟩⟩

theorem covering : normalized Z ∈ etaleTopology S := by
  apply etaleTopology.transitive (cover Z)
  intro T f h
  refine etaleTopology.superset_covering ?_ (Frame.covering (Z:=T) (payload Z f h).value)
  intro U g hg
  obtain ⟨a⟩ := normalizes (payload Z f h) g hg
  exact ⟨(domain Z).downward_closed h g,⟨a.adjust (change Z f h g)⟩⟩

def localNormal (f : T ⟶ S) (h : normalized Z f) : Clutching.Normal (payload Z f h.choose) :=
  Classical.choice h.choose_spec

def recover : Section (roots m r) S where
  domain := normalized Z
  cover := covering Z
  obj f h := (localNormal Z f h).obj
  change f h g := (localNormal Z f h).transition
    (localNormal Z (g ≫ f) ((normalized Z).downward_closed h g)) g (change Z f h.choose g)
  self f h := by
    rw [identity]
    exact (localNormal Z f h).transition_id
  cocycle f h g l := by rw [Clutching.Normal.transition_comp,cocycle]; rfl

def iso (f : T ⟶ S) (h : normalized Z f) :
    frame ((recover Z).obj f h) ⟶ payload Z f h.choose :=
  (localNormal Z f h).iso

theorem transition (f : T ⟶ S) (h : normalized Z f) (g : U ⟶ T) :
    frameHom _ _ ((recover Z).change f h g) =
      inv (reset ((recover Z).obj f h) g) ≫ Framed.res g (iso Z f h) ≫
      change Z f h.choose g ≫ inv (iso Z (g ≫ f) ((normalized Z).downward_closed h g)) :=
  (localNormal Z f h).transition_frame (localNormal Z _ _) _ _

end Line.LineBundleRootData

end LeanK6.Divisibility.RootAlgebra.Ratios
end
