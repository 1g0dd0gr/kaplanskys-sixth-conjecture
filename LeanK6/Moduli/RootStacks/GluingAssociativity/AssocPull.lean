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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocNatural

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 71000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical CategoryTheory.Prod
open Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open RootComparison.Etale.Clutching.Framed RootComparison.Etale.Gerbe
open LeanK6.PeriodMaps.Spheres
variable {S T U V : Site}
variable {m t s n a r : ℕ} [NeZero r]
variable {ι : Type} {d : ι → ℕ} [∀ i, Fact (2 ≤ d i)] {P Q : Plan d n}

variable [hn : Fact (2 ≤ n)]

def pullEach (d : ι → ℕ) [∀ i, Fact (2 ≤ d i)] (r : ℕ) [NeZero r] (f : T ⟶ S) :
    (∀ i, On (d i) r S) ⥤ (∀ i, On (d i) r T) where
  obj X i := (X i).restrict f
  map u i := (u i).restrict f
  map_id _ := rfl
  map_comp u v := funext fun i => (u i).restrict_comp (v i) f

theorem projection_nat (P : Plan d n) (f : T ⟶ S) {X Y : ∀ i, On (d i) r S}
    (u : ∀ i, X i ⟶ Y i) :
    (P.descend (X:=X) (Y:=Y) (𝟙 S) u).restrict f ≫ P.projection Y f =
      P.projection X f ≫
        P.descend (X:=fun i => (X i).restrict f) (Y:=fun i => (Y i).restrict f) (𝟙 T)
          (fun i => (u i).restrict f) := by
  have a := P.descend_join (X:=X) (Y:=Y) (Z:=fun i => (Y i).restrict f)
    (𝟙 S) f u (fun i => 𝟙 ((Y i).restrict f))
  have b := P.descend_join (X:=X) (Y:=fun i => (X i).restrict f)
    (Z:=fun i => (Y i).restrict f) f (𝟙 T)
    (fun i => 𝟙 ((X i).restrict f)) (fun i => (u i).restrict f)
  refine a.symm.trans (Eq.trans ?_ b)
  apply congrArg (fun w : ∀ i, (X i).restrict f ⟶ (Y i).restrict f =>
    P.descend (X:=X) (Y:=fun i => (Y i).restrict f) f w)
  funext i
  let v : (X i).restrict f ⟶ (Y i).restrict f := (u i).restrict f
  change v ≫ 𝟙 _ = 𝟙 _ ≫ v
  rw [Category.id_comp,Category.comp_id]

def projectionIso (P : Plan d n) (r : ℕ) [NeZero r] (f : T ⟶ S) :
    P.operation r S ⋙ Section.pull (roots n r) f ≅ pullEach d r f ⋙ P.operation r T :=
  NatIso.ofComponents (fun X => asIso (P.projection X f)) (fun {_ _} u => P.projection_nat f u)
end LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
end
