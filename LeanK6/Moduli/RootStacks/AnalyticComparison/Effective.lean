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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.Descent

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

variable [Regular A] {S : Cover Y}

namespace Descent
variable (F : Descent A S)

def value (t : Y) := (F.part (S.pick t)).obj (S.home t)

def into {i : S.I} (t : S.U i) : (F.part i).obj t ⟶ F.value t :=
  F.atOverlap t.property (S.mem _)

def chart (i t : Y) : Frame (F.value t) :=
  if h : t ∈ S.U (S.pick i) then
    ((F.part (S.pick i)).chart (S.home i) ⟨t,h⟩).push (F.into ⟨t,h⟩)
  else Frame.self _

theorem chart_eq {i t : Y} (h : t ∈ S.U (S.pick i)) :
    F.chart i t = ((F.part (S.pick i)).chart (S.home i) ⟨t,h⟩).push (F.into ⟨t,h⟩) :=
  dite_eq_left h

theorem into_near {i : S.I} (t : S.U i) :
    ArrowNear A (fun x : S.U i =>
      ((F.part i).chart t x).view (F.chart t x) (F.into x)) t := by
  apply S.near_fst t.property (S.mem t)
  have h := (F.change i (S.pick t)).cont ⟨t,t.property,S.mem _⟩
  refine h.congr (Filter.Eventually.of_forall (fun x => ?_))
  change pack (((F.part i).chart t (S.fst i (S.pick t) x)).view
      ((F.part (S.pick t)).chart (S.home t) (S.snd i (S.pick t) x))
        (F.atOverlap x.property.1 x.property.2)) =
    pack (((F.part i).chart t (S.fst i (S.pick t) x)).view
      (F.chart t x) (F.into (S.fst i (S.pick t) x)))
  rw [F.chart_eq x.property.2]
  simp only [Frame.view,Frame.push,into,Cover.fst,Cover.snd,ContinuousMap.coe_mk,
    IsIso.inv_comp,inv_at,← Category.assoc,comp_at]

def glued : Family A Y where
  obj := F.value
  chart := F.chart
  coherent i := by
    filter_upwards [S.eventually_on (S.mem i) ((F.part (S.pick i)).coherent (S.home i))] with j h
    obtain ⟨hj,h⟩ := h
    apply (Near.on_open (S.isOpen _) hj).mp
    have c := h.mul (F.into_near ⟨j,hj⟩)
    refine c.congr (Filter.Eventually.of_forall (fun x => ?_))
    change pack (((F.part (S.pick i)).chart (S.home i) x).view
      ((F.part (S.pick i)).chart ⟨j,hj⟩ x) (𝟙 _) ≫
      ((F.part (S.pick i)).chart ⟨j,hj⟩ x).view (F.chart j x) (F.into x)) =
      pack ((F.chart i x).view (F.chart j x) (𝟙 _))
    rw [F.chart_eq x.property,Frame.view_comp]
    simp [Frame.view,Frame.push]

def localIso : F ⟶ ofFamily S F.glued where
  localMap _ := ⟨F.into,F.into_near⟩
  agree hi hj := by
    change F.atOverlap hi (S.mem _) ≫ 𝟙 _ = F.atOverlap hi hj ≫ F.atOverlap hj (S.mem _)
    rw [Category.comp_id,comp_at]

variable {F} {X Z : Family A Y}

theorem match_on (p : ofFamily S X ⟶ ofFamily S Z) {i j : S.I} {t : Y}
    (hi : t ∈ S.U i) (hj : t ∈ S.U j) :
    (p.localMap i).app ⟨t,hi⟩ = (p.localMap j).app ⟨t,hj⟩ := by
  have e := p.agree hi hj
  change (p.localMap i).app ⟨t,hi⟩ ≫ 𝟙 _ = 𝟙 _ ≫ (p.localMap j).app ⟨t,hj⟩ at e
  rwa [Category.comp_id,Category.id_comp] at e

def descend (p : ofFamily S X ⟶ ofFamily S Z) : X ⟶ Z where
  app t := (p.localMap (S.pick t)).app (S.home t)
  cont t := by
    apply (Near.on_open (S.isOpen _) (S.mem t)).mp
    refine ((p.localMap (S.pick t)).cont (S.home t)).congr
      (Filter.Eventually.of_forall (fun x => ?_))
    exact congrArg (fun a => pack ((X.chart t x).view (Z.chart t x) a))
      (match_on p x.property (S.mem x))

def fullyFaithful (A : Orbifold.Atlas) [Regular A] (S : Cover Y) :
    (restriction A S).FullyFaithful where
  preimage p := descend (S:=S) p
  map_preimage p := Hom.ext fun _ => Family.Hom.ext fun t =>
    match_on (S:=S) p (S.mem _) t.property
  preimage_map _ := rfl

instance isEquivalence (A : Orbifold.Atlas) [Regular A] (S : Cover Y) :
    (restriction A S).IsEquivalence where
  faithful := (fullyFaithful A S).faithful
  full := (fullyFaithful A S).full
  essSurj := ⟨fun F => ⟨F.glued,⟨(asIso F.localIso).symm⟩⟩⟩

def effective (A : Orbifold.Atlas) [Regular A] (S : Cover Y) :
    Family A Y ≌ Descent A S := (restriction A S).asEquivalence

end Descent

end LeanK6.Divisibility.RootComparison
end
