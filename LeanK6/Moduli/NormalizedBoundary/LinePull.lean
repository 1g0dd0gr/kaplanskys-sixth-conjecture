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

public import LeanK6.Moduli.NormalizedBoundary.Lines

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 54000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]
variable {S T U V : Site}

open RootAlgebra.Ratios

def LineObject.forget (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (S : Site) :
    LineObject m r S ⥤ Line.Roots m r S where
  obj X := X.obj
  map u := u.map
  map_id _ := rfl
  map_comp _ _ := rfl

def liftIso {A : Type 1} [Category.{1} A] (F G : A ⥤ LineObject m r S)
    (e : F ⋙ LineObject.forget m r S ≅ G ⋙ LineObject.forget m r S)
    (h : ∀ X, (F.obj X).components = (G.obj X).components) : F ≅ G := by
  let p (X : A) : F.obj X ⟶ G.obj X := ⟨e.hom.app X,h X⟩
  refine NatIso.ofComponents (fun X => asIso (p X)) ?_
  intro X Y u
  exact LineObject.Hom.ext (e.hom.naturality u)

def classify_pull (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (f : T ⟶ S) :
    Object.pull m r f ⋙ classify m r T ≅ classify m r S ⋙ LineObject.pull m r f :=
  liftIso _ _
    (Functor.isoWhiskerLeft (Object.forget m r S) (Line.naturalAt m r f)) (fun _ => rfl)

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
