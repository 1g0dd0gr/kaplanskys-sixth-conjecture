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

public import LeanK6.Moduli.NormalizedBoundary.Gluing
public import LeanK6.Moduli.NormalizedBoundary.Groupoid

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 98000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical
variable {m r : ℕ} [Fact (2 ≤ m)]
variable {S T U V : Site}

def OnCut (D : Cut m) (W : Ambient m r S) : Prop :=
  ∀ {T : Site} (f : T ⟶ S) (h : W.domain f), Slice.OnBranch D (read (W.obj f h))

variable {D : Cut m} {W : Ambient m r S}

theorem chart_onCut (p : Fiber W) (hp : p.val = Components.oneAt S.unop D) :
    OnCut D W := by
  intro T f h
  apply (Slice.branch_lifts _ _).mpr
  exact ⟨p.chart f h,by rw [Fiber.chart_components,hp,Components.pull_oneAt]⟩

theorem onCut_iff (D : Cut m) (W : Ambient m r S) :
    OnCut D W ↔ ∃! p : Fiber W, p.val = Components.oneAt S.unop D := by
  constructor
  · intro h
    have k {T : Site} (f : T ⟶ S) (hf : W.domain f) :=
      (Slice.branch_lifts _ _).mp (h f hf)
    let b : ChartFamily W := {
      point f hf := (k f hf).choose
      agreement f hf g := by
        apply Slice.Lifts.ext
        rw [Slice.Lifts.change_components,Slice.Lifts.push_components,
          (k f hf).choose_spec,(k (g ≫ f) _).choose_spec,Components.map_oneAt] }
    let p := (chartEquiv W).symm b
    have hp : p.family = b := (chartEquiv W).apply_symm_apply b
    have e : p.val = Components.oneAt S.unop D := by
      refine Components.unique W.cover _ _ fun f hf => ?_
      have t : p.chart f hf = b.point f hf := congrArg (fun c => c.point f hf) hp
      rw [Components.pull_oneAt,← Fiber.chart_components p f hf,t]
      exact (k f hf).choose_spec
    exact ⟨p,e,fun q hq => Subtype.ext (hq.trans e.symm)⟩
  rintro ⟨p,hp,_⟩
  exact chart_onCut p hp

theorem onCut_equations (D : Cut m) (W : Ambient m r S) :
    OnCut D W ↔ Equations W (Components.oneAt S.unop D) := by
  constructor
  · intro h
    obtain ⟨p,hp,_⟩ := (onCut_iff D W).mp h
    exact hp ▸ p.property
  intro h
  exact chart_onCut ⟨_,h⟩ rfl

def chosen (D : Cut m) (W : Ambient m r S) (h : OnCut D W) : Object m r S :=
  ⟨W,Components.oneAt S.unop D,(onCut_equations D W).mp h⟩

theorem chosen_pull (D : Cut m) (W : Ambient m r S) (h : OnCut D W) (f : T ⟶ S) :
    OnCut D (W.restrict f) :=
  chart_onCut ((chosen D W h).point.pull f) (Components.pull_oneAt D f)

namespace Object

theorem onCut (X : Object m r S) (h : X.components = Components.oneAt S.unop D) :
    OnCut D X.obj :=
  chart_onCut X.point h

theorem locally_onCut (X : Object m r S) :
    ∃ P : Sieve S, P ∈ etaleTopology S ∧ ∀ {T : Site} (f : T ⟶ S), P f →
      ∃ D : Cut m, (X.restrict f).components = Components.oneAt T.unop D ∧
        OnCut D (X.obj.restrict f) := by
  refine ⟨X.components.constant,X.components.covering,?_⟩
  rintro T f ⟨D,h⟩
  exact ⟨D,h,(X.restrict f).onCut h⟩

theorem unique_cut [IsDomain S.unop] (X : Object m r S) :
    ∃! D, X.components = Components.oneAt S.unop D :=
  X.components.existsUnique_oneAt

def index [IsDomain S.unop] (X : Object m r S) : Cut m := X.unique_cut.choose

theorem at_index [IsDomain S.unop] (X : Object m r S) :
    X.components = Components.oneAt S.unop X.index := X.unique_cut.choose_spec.1

theorem index_iff [IsDomain S.unop] (X : Object m r S) (D : Cut m) :
    X.index = D ↔ X.components = Components.oneAt S.unop D :=
  ⟨fun h => h ▸ X.at_index,fun h => (X.unique_cut.choose_spec.2 D h).symm⟩

theorem no_exchange [NeZero r] [IsDomain S.unop] {X Y : Object m r S} (u : X ⟶ Y) :
    X.index = Y.index :=
  (X.index_iff Y.index).mpr (u.agree.trans Y.at_index)

end Object

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
