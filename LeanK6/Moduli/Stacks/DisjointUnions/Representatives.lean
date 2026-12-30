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

public import LeanK6.Moduli.Stacks.DisjointUnions.LocalSystems
public import LeanK6.Moduli.Stacks.Orbifolds.ClutchRepresentative

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Orbifold.Coproduct

open CategoryTheory

variable {ι : Type} (A : ι → Atlas) (a : ∀ i, Representatives (A i).Orb)

def lift (E : LocalSystem (atlas A).Orb) (ss : E.Semisimple) : E.H →ₗ[ℂ] E.Z :=
  (cocycles A E).symm.toLinearMap.comp (LinearMap.pi fun i =>
    ((a i).lift (E.pull (embed A i)) ((semisimple_iff A E).mp ss i)).comp
      (E.pullH (embed A i)))

theorem restrict_lift (E : LocalSystem (atlas A).Orb) (ss : E.Semisimple) (c : E.H)
    (i : ι) :
    E.pullZ (embed A i) (lift A a E ss c) =
      (a i).lift (E.pull (embed A i)) ((semisimple_iff A E).mp ss i) (E.pullH (embed A i) c) :=
  restrict_assembleZ A E _ i

def representatives : Representatives (atlas A).Orb where
  lift := lift A a
  represents E ss c := by
    refine class_ext A E fun i => ?_
    exact (congrArg (E.pull (embed A i)).classOf (restrict_lift A a E ss c i)).trans
      ((a i).represents _ _ _)
  natural {E L} P ss tt c := by
    obtain ⟨b,rfl⟩ := E.class_surjective c
    refine cocycle_ext A L fun i => ?_
    exact (restrict_lift A a L tt _ i).trans
      (((a i).natural (P.restrict (embed A i)) ((semisimple_iff A E).mp ss i)
        ((semisimple_iff A L).mp tt i) (E.pullH (embed A i) (E.classOf b))).trans
        (congrArg (P.restrict (embed A i)).pushZ (restrict_lift A a E ss (E.classOf b) i).symm))

theorem embed_admissible (i : ι) :
    (a i).Admissible (representatives A a) (embed A i) where
  semisimple E ss := (semisimple_iff A E).mp ss i
  pull E ss c := (restrict_lift A a E ss c i).symm

theorem lift_apply (E : LocalSystem (atlas A).Orb) (ss : E.Semisimple) (c : E.H)
    {i : ι} {x y : (A i).Orb} (p : x ⟶ y) :
    ((representatives A a).lift E ss c).val _ _ ((embed A i).map p) =
      ((a i).lift (E.pull (embed A i)) ((semisimple_iff A E).mp ss i)
        (E.pullH (embed A i) c)).val x y p :=
  congrArg (fun b => b.val x y p) (restrict_lift A a E ss c i)

end LeanK6.Divisibility.Orbifold.Coproduct
end
