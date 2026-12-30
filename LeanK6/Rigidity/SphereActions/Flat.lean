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

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Algebra.Module.LocallyConvex

@[expose] public section

set_option autoImplicit false

/-! §4.1. Parallel transport with values in a discrete group. A step
function gives the transport between nearby points of a space. A function
along a map to the space is flat when it varies by the steps. On a simply
connected parameter space there is a flat function, and on a connected one
two flat functions differ by a constant. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Filter

theorem eventually_same {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [DiscreteTopology Y]
    {f : X → Y} {x : X} (h : ContinuousAt f x) : ∀ᶠ y in 𝓝 x, f y = f x :=
  h.eventually_mem (mem_nhds_discrete.mpr rfl : {f x} ∈ 𝓝 (f x))

/-- Transport between nearby points. -/
structure Step (B G : Type*) [TopologicalSpace B] [Group G] where
  val : B → B → G
  germ : ∀ b, ∀ᶠ x in 𝓝 b, ∀ᶠ y in 𝓝 x, val b y = val b x * val x y

namespace Step
variable {B G : Type*} [TopologicalSpace B] [Group G] (τ : Step B G)

theorem self (b : B) : τ.val b b = 1 := by
  have h : τ.val b b = τ.val b b * τ.val b b := (τ.germ b).self_of_nhds.self_of_nhds
  exact mul_eq_left.mp h.symm

/-- Functions which vary by the steps. -/
def Flat {S : Type*} [TopologicalSpace S] (H : S → B) (f : S → G) : Prop :=
  ∀ s, ∀ᶠ t in 𝓝 s, f t = f s * τ.val (H s) (H t)

variable {τ} {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {H : S → B} {f g : S → G}

theorem Flat.comp (h : τ.Flat H f) {k : T → S} (hk : Continuous k) :
    τ.Flat (H ∘ k) (f ∘ k) := fun t =>
  (hk.tendsto t).eventually (h (k t))

theorem Flat.mul_left (h : τ.Flat H f) (c : G) : τ.Flat H (fun s => c * f s) := fun s => by
  filter_upwards [h s] with t ht
  rw [ht,mul_assoc]

/-- Two flat functions on a connected space differ by a constant. -/
theorem Flat.ratio [PreconnectedSpace S] (hf : τ.Flat H f) (hg : τ.Flat H g) (s t : S) :
    f s * (g s)⁻¹ = f t * (g t)⁻¹ := by
  have loc : IsLocallyConstant (fun s => f s * (g s)⁻¹) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    filter_upwards [hf s,hg s] with t h₁ h₂
    rw [h₁,h₂,mul_inv_rev,mul_assoc,mul_inv_cancel_left]
  exact loc.apply_eq_of_preconnectedSpace s t

theorem Flat.unique [PreconnectedSpace S] (hf : τ.Flat H f) (hg : τ.Flat H g) {s : S}
    (e : f s = g s) : f = g := by
  funext t
  have h := hf.ratio hg s t
  rw [e,mul_inv_cancel] at h
  exact (mul_inv_eq_one.mp h.symm)

/-- The transport between two parameters does not depend on the flat function. -/
theorem Flat.transport [PreconnectedSpace S] (hf : τ.Flat H f) (hg : τ.Flat H g) (s t : S) :
    (f s)⁻¹ * f t = (g s)⁻¹ * g t := by
  have h := hf.ratio hg s t
  rw [mul_inv_eq_iff_eq_mul] at h
  rw [h]
  group

variable (τ) in
/-- The points near b for which the transport from b composes. -/
def near (b : B) : Set B := interior {x | ∀ᶠ y in 𝓝 x, τ.val b y = τ.val b x * τ.val x y}

theorem mem_near (b : B) : b ∈ τ.near b := mem_interior_iff_mem_nhds.mpr (τ.germ b)

theorem near_spec {b x : B} (h : x ∈ τ.near b) : ∀ᶠ y in 𝓝 x, τ.val b y = τ.val b x * τ.val x y :=
  interior_subset (s := {x | ∀ᶠ y in 𝓝 x, τ.val b y = τ.val b x * τ.val x y}) h

local instance : TopologicalSpace G := ⊥
local instance : DiscreteTopology G := ⟨rfl⟩

variable (τ) in
/-- The covering space of germs of flat functions. -/
def core : FiberBundleCore B B G where
  baseSet := τ.near
  isOpen_baseSet _ := isOpen_interior
  indexAt := id
  mem_baseSet_at := mem_near
  coordChange b c x v := v * (τ.val b x * (τ.val c x)⁻¹)
  coordChange_self b x _ v := by rw [mul_inv_cancel,mul_one]
  continuousOn_coordChange b c := by
    rintro ⟨x,v⟩ ⟨⟨hb,hc⟩,-⟩
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := v * (τ.val b x * (τ.val c x)⁻¹))).congr
    have h₁ : ∀ᶠ p : B × G in 𝓝 (x,v), τ.val b p.1 = τ.val b x * τ.val x p.1 :=
      (continuous_fst.tendsto (x,v)).eventually (near_spec hb)
    have h₂ : ∀ᶠ p : B × G in 𝓝 (x,v), τ.val c p.1 = τ.val c x * τ.val x p.1 :=
      (continuous_fst.tendsto (x,v)).eventually (near_spec hc)
    have h₃ : ∀ᶠ p : B × G in 𝓝 (x,v), p.2 = v :=
      eventually_same (f := Prod.snd) continuous_snd.continuousAt
    filter_upwards [h₁,h₂,h₃] with p e₁ e₂ e₃
    rw [e₁,e₂,e₃]
    group
  coordChange_comp a b c x _ v := by group

/-- Transport exists along a map from a simply connected space. -/
theorem exists_flat [SimplyConnectedSpace S] [LocallyPathConnectedSpace S] (hH : Continuous H)
    (s₀ : S) (v : G) : ∃ f : S → G, τ.Flat H f ∧ f s₀ = v := by
  let Z := τ.core
  have cov : IsCoveringMap (Bundle.TotalSpace.proj (F := G) (E := Z.Fiber)) :=
    FiberBundle.isCoveringMap
  obtain ⟨F,⟨h₀,hF⟩,-⟩ := cov.existsUnique_continuousMap_lifts ⟨H,hH⟩ s₀
    (⟨H s₀,v⟩ : Bundle.TotalSpace G Z.Fiber) rfl
  have proj (s : S) : (F s).proj = H s := congrFun hF s
  refine ⟨fun s => (F s).snd,fun s => ?_,?_⟩
  · have src : F s ∈ (Z.localTriv (H s)).source := by
      rw [Z.mem_localTriv_source,proj]
      exact mem_near (H s)
    have c : ContinuousAt (fun t => ((Z.localTriv (H s)) (F t)).2) s :=
      continuous_snd.continuousAt.comp
        (((Z.localTriv (H s)).continuousAt src).comp F.continuous.continuousAt)
    filter_upwards [eventually_same c] with t ht
    change (show G from (F t).snd) * (τ.val (F t).proj (F t).proj * (τ.val (H s) (F t).proj)⁻¹) =
      (show G from (F s).snd) * (τ.val (F s).proj (F s).proj * (τ.val (H s) (F s).proj)⁻¹) at ht
    rw [proj,proj,τ.self (H t),τ.self (H s),one_mul,inv_one,mul_one,mul_one,mul_inv_eq_iff_eq_mul] at ht
    exact ht
  · change (F s₀).snd = v
    rw [h₀]

end Step
end LeanK6.PeriodMaps.Spheres
end
