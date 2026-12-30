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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.Correspondence
public import LeanK6.Moduli.Stacks.Orbifolds.ActionMap

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootComparison
open CategoryTheory LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical

variable {A B : Orbifold.Atlas} {Y Z W : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W]

open LeanK6.PeriodMaps.Harmonic
variable {M : LeanK6.PeriodMaps.Harmonic.Cover} [TopologicalSpace M.space]

instance regularAction : Regular (Action.atlas M) where
  comp p q hp hq := by
    obtain ⟨s,_,u⟩ := (Action.continuous_arrows M _).mp hp
    obtain ⟨_,t,v⟩ := (Action.continuous_arrows M _).mp hq
    exact (Action.continuous_arrows M _).mpr ⟨s,t,u.mul v⟩
  inv p hp := by
    obtain ⟨s,t,u⟩ := (Action.continuous_arrows M _).mp hp
    simp only [← Groupoid.inv_eq_inv]
    exact (Action.continuous_arrows M _).mpr ⟨t,s,u.comp Inv.inv⟩

def homeoSections {f : C(Y,Z)} (S : GroupoidEquivalence.Sections f) (e : Z ≃ₜ W) :
    GroupoidEquivalence.Sections (e.toContinuousMap.comp f) where
  U w := e.symm ⁻¹' S.U (e.symm w)
  mem w := S.mem (e.symm w)
  op w := (S.op (e.symm w)).preimage e.symm.continuous
  s w u := S.s (e.symm w) (e.symm u)
  cont w := (S.cont (e.symm w)).comp e.symm.continuous.continuousOn (fun _ h => h)
  proj w u h := (congrArg e (S.proj (e.symm w) (e.symm u) h)).trans (e.apply_symm_apply _)

namespace Correspondence
variable (P : Correspondence A B) [Regular A] [Regular B]
    {N : Type} [TopologicalSpace N] {f : C(N,A.Obj)} (h : Covers A f)
    (k : (P.normal h).Compatible)

include k in
theorem compatible : P.Compatible := by
  intro Y _ x y p
  let E := (Family.framings (A:=A) (P.base.comp x) (P.base.comp y)).symm.trans
    ((P.frameEquiv h k x y).trans (Family.framings (P.over.comp x) (P.over.comp y)))
  constructor
  · intro hp
    exact (E ⟨p,hp⟩).property.congr (fun t => congrArg pack (P.frame_app h k x y _ t))
  intro hp
  let q := fun t => P.code (x t) (y t) (p t)
  exact (E.symm ⟨q,hp⟩).property.congr (fun t => congrArg pack
    ((P.frame_preimage h k x y _ t).trans ((P.code _ _).symm_apply_apply (p t))))

end Correspondence

namespace Correspondence
variable (P : Correspondence A (Action.atlas M))

abbrev label : C(P.X,M.space) := (Action.chartHomeo M).toContinuousMap.comp P.over

def turn (x y : P.X) : (P.base x ⟶ P.base y) ≃ {g : M.group // g • P.label y = P.label x} :=
  P.code x y

theorem action_compatible
    (forward : ∀ {Y : Type} [TopologicalSpace Y] (x y : C(Y,P.X))
      (a : ∀ t, P.base (x t) ⟶ P.base (y t)),
      Continuous (fun t => pack (a t)) → IsLocallyConstant (fun t => (P.turn (x t) (y t) (a t)).val))
    (back : ∀ {Y : Type} [TopologicalSpace Y] (x y : C(Y,P.X)) (g : M.group)
      (e : ∀ t, g • P.label (y t) = P.label (x t)),
      Continuous (fun t => pack ((P.turn (x t) (y t)).symm ⟨g,e t⟩))) :
    P.Compatible := by
  intro Y _ x y a
  constructor
  · intro h
    exact (Action.continuous_arrows M _).mpr
      ⟨P.over.continuous.comp x.continuous,P.over.continuous.comp y.continuous,forward x y a h⟩
  intro h
  let g := fun t => (P.turn (x t) (y t) (a t)).val
  have c : IsLocallyConstant g := ((Action.continuous_arrows M _).mp h).2.2
  apply Near.continuous_iff.mpr
  intro t
  let s := {u | g u = g t}
  have e (u : s) : g t • P.label (y u) = P.label (x u) := by
    rw [← show g u = g t from u.property]
    exact (P.turn (x u) (y u) (a u)).property
  rw [IsLocallyConstant.iff_eventually_eq] at c
  refine ⟨s,c t,
    continuousOn_iff_continuous_domRestrict.mpr ?_⟩
  let i := Family.includeOpen s
  refine (back (x.comp i) (y.comp i) (g t) e).congr (fun u => congrArg pack ?_)
  exact ((P.turn (x u) (y u)).symm_apply_eq.mpr (Subtype.ext u.property.symm))

def bridge (k : P.Compatible) : GroupoidEquivalence.Bridge A M where
  X := P.X
  base := P.base
  over := P.label
  left := P.left
  right := homeoSections P.right (Action.chartHomeo M)
  code := P.turn
  code_id x := congrArg Subtype.val (P.code_id x)
  code_comp x y z p q := congrArg Subtype.val (P.code_comp x y z p q)
  continuous_code x y a h := ((Action.continuous_arrows M _).mp ((k x y a).mp h)).2.2
  continuous_change x y g e := by
    apply (k x y _).mpr
    apply (Action.continuous_arrows M _).mpr
    refine ⟨P.over.continuous.comp x.continuous,P.over.continuous.comp y.continuous,?_⟩
    change IsLocallyConstant (fun t => (P.turn (x t) (y t)
      ((P.turn (x t) (y t)).symm ⟨g,e t⟩)).val)
    simp only [Equiv.apply_symm_apply]
    exact IsLocallyConstant.const g

end Correspondence

end LeanK6.Divisibility.RootComparison
end
