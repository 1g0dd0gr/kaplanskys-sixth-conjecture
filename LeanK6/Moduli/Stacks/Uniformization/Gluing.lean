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

public import LeanK6.Moduli.Stacks.Uniformization.Decomposition

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Uniformization
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open Set Filter Topology Metric
open scoped Classical unitInterval ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000
variable {A B C : Orbifold.Atlas} {o x y z : A.Orb} {b : B.Orb}


variable {ι J : Type} {P : ι → Test A.Orb} {Q : J → Test B.Orb}

namespace Decomposition
variable (D : Decomposition P)

open FiniteDescent (Primitive upstairs)
variable (E : LocalSystem A.Orb) (b : E.Z)
    {L : ∀ i, (E.pull (P i).map).Z}
    (w : ∀ i, Primitive (F:=(P i).map) E b (L i))
    (k : ∀ i, Probe.Basic (E.pull (P i).map) (L i))

def offset (x : A.Orb) : E.fiber x :=
  let t := (D.reach x).choose_spec
  (w (D.reach x).choose).value t.choose_spec.choose

include k in
theorem values {i} {u : Point (P i).model} (p : x ⟶ (P i).map.obj u) (hp : Vertical p) :
    D.offset E b w x = (w i).value p := by
  suffices ∀ j, ∀ v : Point (P j).model, ∀ r : x ⟶ (P j).map.obj v, Vertical r →
      (w j).value r = (w i).value p by
    exact this _ _ _ (D.reach x).choose_spec.choose_spec.choose_spec
  intro j v r hr
  obtain rfl := D.disjoint (inv p ≫ r)
  obtain ⟨q,e⟩ := D.square (𝟙 x) r p
  have a := (w i).along _ q r p e
  have t : Vertical ((P i).map.map q) := by
    have m := vertical_comp (vertical_inv hr) hp
    rw [Category.id_comp] at e
    rw [← e,← Category.assoc,Groupoid.inv_comp,Category.id_comp] at m
    exact m
  rw [k i _ (D.basic i _ t),map_zero,add_zero,E.cocycle_id,E.id,zero_add] at a
  exact a

def adjusted : E.Z := b - E.delta (D.offset E b w)

theorem represents : E.classOf (D.adjusted E b w) = E.classOf b := by
  have h : E.classOf (E.delta (D.offset E b w)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
  rw [adjusted,map_sub,h,sub_zero]

include k

theorem normalized : Normalized E (D.adjusted E b w) := by
  intro x y g
  obtain ⟨i,u,r,hr⟩ := D.reach (A.vertex y)
  let p := A.jump g
  change b.val _ _ p - (D.offset E b w _ - E.T p (D.offset E b w _)) = 0
  rw [D.values E b w k (p ≫ r) (vertical_comp ⟨g,rfl⟩ hr),D.values E b w k r hr]
  unfold FiniteDescent.Primitive.value
  rw [b.property,E.comp,map_add]
  abel

theorem recover (i) : E.pullZ (P i).map (D.adjusted E b w) = L i := by
  have ev (u : Point (P i).model) : D.offset E b w ((P i).map.obj u) = (w i).values u := by
    rw [D.values E b w k _ (vertical_id _),FiniteDescent.Primitive.value,E.cocycle_id,E.id,zero_add]
  refine Subtype.ext (funext fun s => funext fun t => funext fun p => ?_)
  change b.val _ _ ((P i).map.map p) - (D.offset E b w _ - E.T _ (D.offset E b w _)) =
    (show E.fiber ((P i).map.obj s) from (L i).val _ _ p)
  rw [ev,ev,(w i).path,sub_sub_cancel]

end Decomposition

end LeanK6.Divisibility.Uniformization
end

