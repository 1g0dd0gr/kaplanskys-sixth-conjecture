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

public import LeanK6.Moduli.RootStacks.Permutations.Along

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
open scoped CategoryTheory.Prod Classical
set_option synthInstance.maxSize 7000

universe u v


open Set Topology Orbifold ChartMaps LeanK6.PeriodMaps.Atlas

namespace Switch
variable {A B X Y : Orbifold.Atlas}
variable {F : LocalMap X B} {G : LocalMap Y B} {P : A.Map X} {Q : A.Map Y}


namespace Along
variable (η : Along F G P Q) {i : X.Obj} {j : Y.Obj} {x y : A.Obj}
variable [LocallyPathConnectedSpace X.Obj] [LocallyPathConnectedSpace Y.Obj]

theorem segment (p : Path x y) (h : x ∈ region F G P Q i j)
    (k : y ∈ region F G P Q i j) (m : range p ⊆ region F G P Q i j) :
    (P.induced ⋙ F.induced).map (A.segment ⟦p⟧) ≫ η.component y =
      η.component x ≫ (Q.induced ⋙ G.induced).map (A.segment ⟦p⟧) := by
  erw [CategoryTheory.Functor.comp_map,CategoryTheory.Functor.comp_map,
    P.map_segment,Q.map_segment,F.map_inside (p.map P.objects) h.1 k.1
      (by rintro _ ⟨t,rfl⟩; exact (m (mem_range_self t)).1),
    G.map_inside (p.map Q.objects) h.2 k.2
      (by rintro _ ⟨t,rfl⟩; exact (m (mem_range_self t)).2)]
  exact η.step_square p h k m

theorem along (p : Path x y) :
    (P.induced ⋙ F.induced).map (A.segment ⟦p⟧) ≫ η.component y =
      η.component x ≫ (Q.induced ⋙ G.induced).map (A.segment ⟦p⟧) := by
  let U := P.induced ⋙ F.induced
  let V := Q.induced ⋙ G.induced
  refine PathClasses.path_induction (fun a : X.Obj × Y.Obj => region F G P Q a.1 a.2)
    (fun i => ((F.op i.1).preimage P.objects).inter ((G.op i.2).preimage Q.objects))
    (fun x => ⟨(P.base.obj x,Q.base.obj x),F.mem _,G.mem _⟩)
    (fun {x y} q => U.map (A.segment ⟦q⟧) ≫ η.component y =
      η.component x ≫ V.map (A.segment ⟦q⟧)) ?_ ?_ ?_ p
  · intro x y q i H
    exact η.segment q (H ⟨0,q.source⟩) (H ⟨1,q.target⟩) H
  · intro x y z p q h k
    erw [A.segment_trans ⟦p⟧ ⟦q⟧,U.map_comp,V.map_comp,Category.assoc,k,← Category.assoc,h,Category.assoc]
  · intro x y p q h k
    rw [← show (⟦p⟧ : Path.Homotopic.Quotient _ _) = ⟦q⟧ from _root_.Quotient.sound h]
    exact k

def induced : (P.induced ⋙ F.induced) ⟶ (Q.induced ⋙ G.induced) where
  app x := η.component (A.point x)
  naturality X Y f := by
    refine A.naturality (F:=P.induced ⋙ F.induced) (G:=Q.induced ⋙ G.induced)
      (fun x => η.component (A.point x)) ?_ ?_ f
    · intro x y p
      obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
      exact η.along p
    · intro x y a
      rw [CategoryTheory.Functor.comp_map,CategoryTheory.Functor.comp_map,
        P.map_jump,Q.map_jump,F.map_jump,G.map_jump]
      exact η.change (F.mem _) (F.mem _) (G.mem _) (G.mem _) a

end Along
end Switch

end LeanK6.Divisibility.Algebraic.Fibered
end
