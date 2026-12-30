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

public import LeanK6.Moduli.Stacks.DisjointUnions.Equivalence
public import LeanK6.Moduli.Stacks.Orbifolds.Prism

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Orbifold.Coproduct

open CategoryTheory
open CategoryTheory.Sigma

variable {ι : Type} (A : ι → Atlas) (E : LocalSystem (atlas A).Orb)

theorem semisimple_iff : E.Semisimple ↔ ∀ i, (E.pull (embed A i)).Semisimple := by
  constructor
  · exact fun ss i x => (ss _).onto (f := (embed A i).mapVertexGroup x)
      (fun u => (embed A i).map_surjective u)
  · intro ss x
    obtain ⟨i,x,rfl⟩ := all_objects A x
    intro W hW
    obtain ⟨U,c,hU⟩ := ss i x W (fun g => hW ((embed A i).map g))
    refine ⟨U,c,fun g => ?_⟩
    obtain ⟨g,rfl⟩ := (embed A i).map_surjective g
    exact hU g

theorem cocycle_ext {b c : E.Z}
    (h : ∀ i, E.pullZ (embed A i) b = E.pullZ (embed A i) c) : b = c := by
  refine Subtype.ext (funext fun x => funext fun y => funext fun p => ?_)
  obtain ⟨i,x,rfl⟩ := all_objects A x
  obtain ⟨j,y,rfl⟩ := all_objects A y
  obtain rfl := same_index A p
  obtain ⟨p,rfl⟩ := (embed A i).map_surjective p
  exact congrArg (fun z => z.val x y p) (h i)

variable (b : ∀ i, (E.pull (embed A i)).Z)

def pieces : (E.pull (join A)).Z where
  val := by
    intro x y p
    cases p with
    | @mk i x y p => exact (b i).val x y p
  property := by
    intro x y z p q
    cases p with
    | @mk i x y p =>
      cases q with
      | @mk _ _ z q => exact (b i).property x y z p q

def assembleZ : E.Z where
  val x y p := (pieces A E b).val _ _ ((split A).map p)
  property := by
    intro x y z p q
    refine (congrArg ((pieces A E b).val _ _) ((split A).map_comp p q)).trans ?_
    refine ((pieces A E b).property _ _ _ ((split A).map p) ((split A).map q)).trans ?_
    exact congrArg (fun g : x ⟶ y =>
        (show E.fiber x from (pieces A E b).val _ _ ((split A).map p)) +
          E.T g ((pieces A E b).val _ _ ((split A).map q))) (join_split A p)

theorem restrict_assembleZ (i : ι) :
    E.pullZ (embed A i) (assembleZ A E b) = b i := by
  refine Subtype.ext (funext fun x => funext fun y => funext fun p => ?_)
  exact congrArg ((pieces A E b).val _ _) (split_embed A p)

def cocycles : E.Z ≃ₗ[ℂ] ∀ i, (E.pull (embed A i)).Z where
  toLinearMap := LinearMap.pi (fun i => E.pullZ (embed A i))
  invFun := assembleZ A E
  left_inv _ := cocycle_ext A E fun i => restrict_assembleZ A E _ i
  right_inv c := funext (restrict_assembleZ A E c)

theorem class_ext {c d : E.H} (h : ∀ i, E.pullH (embed A i) c = E.pullH (embed A i) d) :
    c = d := by
  obtain ⟨u,rfl⟩ := E.class_surjective c
  obtain ⟨v,rfl⟩ := E.class_surjective d
  have h' (i : ι) : ∃ f, (E.pull (embed A i)).delta f =
      E.pullZ (embed A i) u - E.pullZ (embed A i) v :=
    (Submodule.Quotient.eq _).mp (h i)
  choose w hw using h'
  refine (Submodule.Quotient.eq _).mpr ⟨fun x =>
    w ((split A).obj x).1 ((split A).obj x).2,?_⟩
  apply cocycle_ext A E
  intro i
  rw [map_sub]
  exact hw i

theorem class_surjective (c : ∀ i, (E.pull (embed A i)).H) :
    ∃ d : E.H, ∀ i, E.pullH (embed A i) d = c i := by
  choose w hw using fun i => (E.pull (embed A i)).class_surjective (c i)
  refine ⟨E.classOf (assembleZ A E w),fun i => ?_⟩
  exact (congrArg (E.pull (embed A i)).classOf (restrict_assembleZ A E w i)).trans (hw i)

def cohomology : E.H ≃ₗ[ℂ] ∀ i, (E.pull (embed A i)).H :=
  LinearEquiv.ofBijective (LinearMap.pi (fun i => E.pullH (embed A i))) (by
    refine ⟨fun _ _ h => class_ext A E fun i => congrFun h i,fun c => ?_⟩
    obtain ⟨d,hd⟩ := class_surjective A E c
    exact ⟨d,funext hd⟩)

theorem cohomology_apply (c : E.H) (i : ι) :
    cohomology A E c i = E.pullH (embed A i) c := rfl

end LeanK6.Divisibility.Orbifold.Coproduct
end
