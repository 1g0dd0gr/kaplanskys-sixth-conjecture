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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchChart
public import LeanK6.Moduli.Stacks.ChartMaps.Product

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

open Algebraic RootAlgebra

namespace Clutching
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open Orbifold ChartMaps
open scoped CategoryTheory.Prod

namespace Composite

variable {A B C D E : Orbifold.Atlas}

def paired (P : Orbifold.Atlas.Map A C) (Q : Orbifold.Atlas.Map B D)
    (F : Orbifold.Atlas.Family C D E) : Orbifold.Atlas.Map (product A B) E where
  base := (P.base.prod Q.base) ⋙ F.base
  objects := F.objects.comp (P.objects.prodMap Q.objects)
  arrows :=
    let _ : TopologicalSpace (Orbifold.Arrow (A.Obj × B.Obj)) := (product A B).arrows
    F.arrows.comp ((P.arrows.prodMap Q.arrows).comp (continuous_induced_dom (f:=pair A B)))

variable (P : Orbifold.Atlas.Map A C) (Q : Orbifold.Atlas.Map B D)
    (F : Orbifold.Atlas.Family C D E)

theorem horizontal (d : B.Orb) {x y : A.Orb} (p : x ⟶ y) :
    (paired P Q F).induced.map (((ChartMaps.coordinate A B).horizontal d).map p) =
      (F.horizontal (Q.induced.obj d)).map (P.induced.map p) := by
  refine A.induction (fun {x y} p =>
    (paired P Q F).induced.map (((ChartMaps.coordinate A B).horizontal d).map p) =
      (F.horizontal (Q.induced.obj d)).map (P.induced.map p)) ?_ ?_ ?_ p
  · intro x y q
    obtain ⟨q,rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    unfold Orbifold.Atlas.Family.horizontal
    rw [Orbifold.Atlas.Map.map_segment,Orbifold.Atlas.Map.map_segment,P.map_segment,
      Orbifold.Atlas.Map.map_segment]
    rfl
  · intro x y g
    unfold Orbifold.Atlas.Family.horizontal
    rw [Orbifold.Atlas.Map.map_jump,Orbifold.Atlas.Map.map_jump,P.map_jump,Orbifold.Atlas.Map.map_jump]
    change E.jump (F.base.map (P.base.map g ×ₘ Q.base.map (𝟙 (B.point d)))) =
      E.jump (F.base.map (P.base.map g ×ₘ 𝟙 _))
    rw [Q.base.map_id]
  · intro x y z p q hp hq
    rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,hp,hq]

theorem vertical (d : A.Orb) {x y : B.Orb} (p : x ⟶ y) :
    (paired P Q F).induced.map (((ChartMaps.coordinate A B).vertical d).map p) =
      (F.vertical (P.induced.obj d)).map (Q.induced.map p) := by
  refine B.induction (fun {x y} p =>
    (paired P Q F).induced.map (((ChartMaps.coordinate A B).vertical d).map p) =
      (F.vertical (P.induced.obj d)).map (Q.induced.map p)) ?_ ?_ ?_ p
  · intro x y q
    obtain ⟨q,rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    unfold Orbifold.Atlas.Family.vertical
    rw [Orbifold.Atlas.Map.map_segment,Orbifold.Atlas.Map.map_segment,Q.map_segment,
      Orbifold.Atlas.Map.map_segment]
    rfl
  · intro x y g
    unfold Orbifold.Atlas.Family.vertical
    rw [Orbifold.Atlas.Map.map_jump,Orbifold.Atlas.Map.map_jump,Q.map_jump,Orbifold.Atlas.Map.map_jump]
    change E.jump (F.base.map (P.base.map (𝟙 (A.point d)) ×ₘ Q.base.map g)) =
      E.jump (F.base.map (𝟙 _ ×ₘ Q.base.map g))
    rw [P.base.map_id]
  · intro x y z p q hp hq
    rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,hp,hq]

def pairedIso :
    (ChartMaps.coordinate A B).induced ⋙ (paired P Q F).induced ≅
      (P.induced.prod Q.induced) ⋙ F.induced :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro x y g
    rw [Iso.refl_hom,Iso.refl_hom,Category.id_comp,Category.comp_id]
    let k := ChartMaps.coordinate A B
    change (paired P Q F).induced.map ((k.horizontal x.2).map g.1 ≫ (k.vertical y.1).map g.2) =
      (F.horizontal (Q.induced.obj x.2)).map (P.induced.map g.1) ≫
        (F.vertical (P.induced.obj y.1)).map (Q.induced.map g.2)
    rw [CategoryTheory.Functor.map_comp,horizontal,vertical])

end Composite

end Clutching

end LeanK6.Divisibility.RootComparison.Etale
end
