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

public import LeanK6.Rigidity.SphereActions.Lift
public import Mathlib.Topology.Covering.Basic

@[expose] public section

set_option autoImplicit false

/-! §4.1. Functions on the members of an open covering which differ by
locally constant functions. On a space through whose coverings all maps
lift they come from one function, up to locally constant functions. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Filter Set

/-- A set with the discrete topology. -/
def Discrete (V : Type*) := V

namespace Discrete
variable {V : Type*}
instance : TopologicalSpace (Discrete V) := ⊥
instance : DiscreteTopology (Discrete V) := ⟨rfl⟩
end Discrete

section Patch
variable {X V ι : Type*} [TopologicalSpace X] [AddCommGroup V] (B : ι → Set X)
  (oB : ∀ i, IsOpen (B i)) (at_ : X → ι) (mem : ∀ x, x ∈ B (at_ x)) (u : ι → X → V)
  (hu : ∀ i j x, x ∈ B i → x ∈ B j → ∀ᶠ y in 𝓝 x, u i y-u j y = u i x-u j x)

/-- The covering of the germs which differ from the given functions by constants. -/
def germs : FiberBundleCore ι X (Discrete V) where
  baseSet := B
  isOpen_baseSet := oB
  indexAt := at_
  mem_baseSet_at := mem
  coordChange i j x v := (show V from v)+(u i x-u j x)
  coordChange_self i x _ v := by
    change (show V from v)+(u i x-u i x) = v
    rw [sub_self,add_zero]
  continuousOn_coordChange i j := by
    rintro ⟨x,v⟩ ⟨⟨hi,hj⟩,-⟩
    refine ContinuousAt.continuousWithinAt ?_
    have e : ∀ᶠ p : X × Discrete V in 𝓝 (x,v),
        ((show V from p.2)+(u i p.1-u j p.1) : V) = (show V from v)+(u i x-u j x) := by
      have h₁ := (continuous_fst (X := X) (Y := Discrete V)).tendsto (x,v) |>.eventually (hu i j x hi hj)
      have h₂ := (continuous_snd (X := X) (Y := Discrete V)).tendsto (x,v) |>.eventually
        ((isOpen_discrete {v}).mem_nhds rfl)
      filter_upwards [h₁,h₂] with p e₁ e₂
      rw [e₁]
      exact congrArg (fun w : V => w+(u i x-u j x)) e₂
    exact (tendsto_const_nhds (α := X × Discrete V) (x := (show Discrete V from
      ((show V from v)+(u i x-u j x) : V)))).congr' (e.mono fun p hp => hp.symm)
  coordChange_comp i j k x _ v := by
    change (show V from v)+(u i x-u j x)+(u j x-u k x) = (show V from v)+(u i x-u k x)
    abel

include oB mem hu in
/-- Functions which differ by locally constant functions come from one function. -/
theorem Paving.exists_patch {S N : Type*} [TopologicalSpace S] {P : S → X} [Group N] [MulAction N S]
    (h : Paving P N) [SimplyConnectedSpace S] [LocallyPathConnectedSpace S] [Nonempty X] :
    ∃ F : X → V, ∀ i, ∀ x ∈ B i, ∀ᶠ y in 𝓝 x, F y-u i y = F x-u i x := by
  let Z := germs B oB at_ mem u hu
  have hq : IsCoveringMap (Bundle.TotalSpace.proj : Z.TotalSpace → X) := FiberBundle.isCoveringMap
  let x₀ : X := Classical.arbitrary X
  obtain ⟨F,cF,eF,-⟩ := h.exists_lift hq continuous_id x₀ (⟨x₀,(0 : V)⟩ : Z.TotalSpace) rfl
  let v : X → V := fun x => (F x).2
  refine ⟨fun x => v x+u (at_ x) x,fun i x hx => ?_⟩
  have src : F x ∈ (Z.localTriv i).source :=
    (Z.localTriv i).mem_source.mpr (show (F x).proj ∈ B i by rw [eF x]; exact hx)
  have c : ContinuousAt (fun y => (Z.localTriv i (F y)).2) x :=
    continuous_snd.continuousAt.comp (ContinuousAt.comp (f := F)
      ((Z.localTriv i).continuousAt src) cF.continuousAt)
  have near := c.eventually_mem ((isOpen_discrete {(Z.localTriv i (F x)).2}).mem_nhds rfl)
  have val : ∀ y, (Z.localTriv i (F y)).2 = v y+(u (at_ y) y-u i y) := fun y => by
    rw [Z.localTriv_apply]
    change v y+(u (at_ (F y).proj) (F y).proj-u i (F y).proj) = _
    rw [show (F y).proj = y from eF y]
  filter_upwards [near] with y hy
  have e : (Z.localTriv i (F y)).2 = (Z.localTriv i (F x)).2 := hy
  rw [val,val] at e
  rw [add_sub_assoc,add_sub_assoc]
  exact e
end Patch
end LeanK6.PeriodMaps.Spheres
end
