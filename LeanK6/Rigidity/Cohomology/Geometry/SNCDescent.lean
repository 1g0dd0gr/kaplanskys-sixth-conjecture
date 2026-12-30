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

public import LeanK6.Rigidity.Cohomology.Geometry.SNCWinding
public import LeanK6.Rigidity.Cohomology.Extension.Edge
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! The canonical gauge of a pulled-back local system with trivial
monodromy, and the finite deck representation in that gauge. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open LeanK6.PeriodMaps.Atlas LeanK6.PeriodMaps.Atlas.PathClasses
open Set Filter Topology
set_option maxHeartbeats 1100000
set_option maxRecDepth 4700
set_option synthInstance.maxHeartbeats 140000
set_option linter.unusedSectionVars false
universe u v

variable {X Y G I : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
  (D : Atlas.Charts X G I) (q : C(Y,X)) (o : Y)

structure Gauge where
  value : Y → G
  base : value o = 1
  transport : ∀ {a b : Y} (p : Path a b), value b = value a * D.T (p.map q.continuous)

namespace Gauge

def from_trivial [PathConnectedSpace Y]
    (h : ∀ γ : Path o o, D.T (γ.map q.continuous) = 1) : Gauge D q o := by
  let p (x : Y) : Path o x := (PathConnectedSpace.joined o x).some
  refine ⟨fun x => D.T ((p x).map q.continuous),h (p o),fun {x y} γ => ?_⟩
  have e := h (((p x).trans γ).trans (p y).symm)
  rw [Path.map_trans,Path.map_trans,←Path.map_symm,D.read_trans,D.read_trans,D.read_symm] at e
  exact (mul_inv_eq_one.mp e).symm

def from_holonomy [PathConnectedSpace Y]
    (h : (D.holonomy (q o)).comp (push q.continuous o) = 1) :
    Gauge D q o := from_trivial D q o fun γ => by
  have e := DFunLike.congr_fun h (PathClasses.loop γ)
  change D.holonomy (q o) (push q.continuous o (PathClasses.loop γ)) = 1 at e
  rw [push_loop,D.holonomy_loop] at e
  exact inv_eq_one.mp e

theorem canonical [PathConnectedSpace Y] (S T : Gauge D q o) (y : Y) :
    S.value y = T.value y := by
  let p : Path o y := (PathConnectedSpace.joined o y).some
  rw [S.transport p,T.transport p,S.base,T.base]

theorem near [LocallyPathConnectedSpace Y] (T : Gauge D q o) (i : I) (y : Y) (v : q y ∈ D.U i) :
    ∀ᶠ z in 𝓝 y, T.value z = T.value y * (D.g i (q y))⁻¹ * D.g i (q z) := by
  obtain ⟨A,⟨n,c⟩,sub⟩ := (path_connected_basis y).mem_iff.mp
    (((D.op i).preimage q.continuous).mem_nhds v)
  filter_upwards [n] with z hz
  obtain ⟨p,hp⟩ := c.joinedIn y (mem_of_mem_nhds n) z hz
  rw [T.transport p,D.in_chart _ i (fun t => sub (hp t)),Atlas.Charts.val,mul_assoc]

theorem read_cast {x x' y y' : X} (p : Path x y) (a : x' = x) (b : y' = y) :
    D.T (p.cast a b) = D.T p := by
  subst x'
  subst y'
  rfl

section Deck
variable {H : Type*} [Group H] [PathConnectedSpace Y]
  (T : Gauge D q o) (A : Deck q H)

theorem move_formula (g : H) (x : Y) :
    T.value (A.move g x) = T.value (A.move g o) * T.value x := by
  let p : Path o x := (PathConnectedSpace.joined o x).some
  have e : ((p.map (A.move g).continuous).map q.continuous) =
      (p.map q.continuous).cast (A.move_eq g o) (A.move_eq g x) :=
    Path.ext (funext fun t => A.move_eq g (p t))
  rw [T.transport (p.map (A.move g).continuous),T.transport p,T.base,one_mul,e,read_cast]

def deckRep : H →* G where
  toFun g := (T.value (A.move g o))⁻¹
  map_one' := by rw [A.one,T.base,inv_one]
  map_mul' g h := by 
    rw [A.mul,move_formula D q o T A h (A.move g o),mul_inv_rev]

theorem move_rep (g : H) (x : Y) :
    T.value (A.move g x) = (deckRep D q o T A g)⁻¹ * T.value x := by
  simpa only [deckRep,MonoidHom.coe_mk,OneHom.coe_mk,inv_inv] using! move_formula D q o T A g x

end Deck
end Gauge

end LeanK6.PeriodMaps.Sphere.Geo.SNC
end


/-! On the punctured cover a flat section is exactly a locally
constant function obeying the gauge's deck equivariance. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open LeanK6.PeriodMaps.Atlas
open Set Filter Topology
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

variable {X Y K V I H : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [Field K] [AddCommGroup V] [Module K V] [Group H]
  (D : Atlas.Charts X (V ≃ₗ[K] V) I) (q : C(Y,X)) (o : Y)
  (T : Gauge D q o) (A : Deck q H) (O : Set X)

abbrev Above := ↥(q ⁻¹' O)

def insideMove (g : H) (y : Above q O) : Above q O :=
  ⟨A.move g y.val, by change q (A.move g y.val) ∈ O; rw [A.move_eq]; exact y.property⟩

variable [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]

def Invariant (f : Above q O → V) : Prop :=
  ∀ g y, f (insideMove q A O g y) = (Gauge.deckRep D q o T A g).symm (f y)

def Lifted (s : X → V) (y : Above q O) : V := T.value y.val (s (q y.val))

theorem lifted_local (s : X → V) (flat : LocalSystems.Edge.Flat D O s) :
    IsLocallyConstant (Lifted D q o T O s) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro y
  obtain ⟨i,hi⟩ := D.cov (q y.val)
  have first := Gauge.near D q o T i y.val hi
  have second := flat i (q y.val) y.property hi
  filter_upwards [continuous_subtype_val.continuousAt.eventually first,
    (q.continuous.comp continuous_subtype_val).continuousAt.eventually second] with z h f
  change T.value z.val (s (q z.val)) = T.value y.val (s (q y.val))
  rw [h]
  change T.value y.val ((D.g i (q y.val)).symm (D.g i (q z.val) (s (q z.val)))) =
    T.value y.val (s (q y.val))
  rw [show D.g i (q z.val) (s (q z.val)) = D.g i (q y.val) (s (q y.val)) from f,
    LinearEquiv.symm_apply_apply]

theorem lifted_invariant (s : X → V) : Invariant D q o T A O (Lifted D q o T O s) := by
  intro g y
  change T.value (A.move g y.val) (s (q (A.move g y.val))) =
    (Gauge.deckRep D q o T A g).symm (T.value y.val (s (q y.val)))
  rw [Gauge.move_rep,A.move_eq]
  rfl

theorem descend_exists (openO : IsOpen O) (f : LocallyConstant (Above q O) V)
    (inv : Invariant D q o T A O f) :
    ∃ s : X → V, LocalSystems.Edge.Flat D O s ∧ ∀ y : Above q O, Lifted D q o T O s y = f y := by
  classical
  choose t ht using A.onto
  let s (x : X) : V := if hx : x ∈ O then
    (T.value (t x)).symm (f ⟨t x,show q (t x) ∈ O by rwa [ht]⟩) else 0
  have eq (y : Above q O) : Lifted D q o T O s y = f y := by
    let w : Above q O := ⟨t (q y.val),by
      change q (t (q y.val)) ∈ O
      rw [ht]
      exact y.property⟩
    obtain ⟨g,hg⟩ := (A.orbit w.val y.val).mp (ht _)
    have hy : insideMove q A O g w = y := Subtype.ext hg
    change T.value y.val (s (q y.val)) = _
    have s_eq : s (q y.val) = (T.value w.val).symm (f w) := dite_eq_left y.property
    rw [s_eq,←hy]
    -- Use the computation before replacing the chosen fibre point.
    change T.value (A.move g w.val) ((T.value w.val).symm (f w)) =
      f (insideMove q A O g w)
    rw [Gauge.move_rep,inv]
    change (Gauge.deckRep D q o T A g).symm
      (T.value w.val ((T.value w.val).symm (f w))) =
      (Gauge.deckRep D q o T A g).symm (f w)
    rw [LinearEquiv.apply_symm_apply]
  refine ⟨s,?_ ,eq⟩
  intro i x hx hi
  let y : Above q O := ⟨t x,by change q (t x)∈O; rw [ht]; exact hx⟩
  have e : q y.val = x := ht x
  have op : IsOpen (q ⁻¹' O) := openO.preimage q.continuous
  rw [←e,← A.op.map_nhds_eq (q.continuous.continuousAt (x:=y.val)),
    ← op.isOpenMap_subtype_val.map_nhds_eq (continuous_subtype_val.continuousAt (x:=y))]
  change ∀ᶠ z in 𝓝 y, D.g i (q z.val) (s (q z.val)) = D.g i (q y.val) (s (q y.val))
  have near := Gauge.near D q o T i y.val (e.symm ▸ hi)
  filter_upwards [continuous_subtype_val.continuousAt.eventually near,
    f.isLocallyConstant.eventually_eq y] with z g k
  have same := (eq z).trans (k.trans (eq y).symm)
  change T.value z.val (s (q z.val)) = T.value y.val (s (q y.val)) at same
  rw [g] at same
  change T.value y.val ((D.g i (q y.val)).symm (D.g i (q z.val) (s (q z.val)))) =
    T.value y.val (s (q y.val)) at same
  apply (D.g i (q y.val)).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact (T.value y.val).injective same

include A in
theorem descend_unique (s t : X → V)
    (e : ∀ y : Above q O, Lifted D q o T O s y = Lifted D q o T O t y) :
    Set.EqOn s t O := by
  intro x hx
  obtain ⟨y,rfl⟩ := A.onto x
  exact (T.value y).injective (e ⟨y,hx⟩)

def FlatSection :=
  {s : O → V // ∃ f : X → V, LocalSystems.Edge.Flat D O f ∧ ∀ x : O, s x = f x.val}

abbrev InvariantSection := {f : LocallyConstant (Above q O) V // Invariant D q o T A O f}

def liftSection (s : FlatSection D O) : InvariantSection D q o T A O := by
  let out (y : Above q O) := T.value y.val (s.val ⟨q y.val,y.property⟩)
  have ex : ∃ f : X → V, LocalSystems.Edge.Flat D O f ∧ out = Lifted D q o T O f := by
    obtain ⟨f,hf,ef⟩ := s.property
    exact ⟨f,hf,funext fun y => congrArg (T.value y.val) (ef ⟨q y.val,y.property⟩)⟩
  refine ⟨⟨out,?_⟩,?_⟩
  · obtain ⟨f,hf,e⟩ := ex
    rw [e]
    exact lifted_local D q o T O f hf
  · obtain ⟨f,_,e⟩ := ex
    change Invariant D q o T A O out
    rw [e]
    exact lifted_invariant D q o T A O f

theorem liftSection_bijective (op : IsOpen O) :
    Function.Bijective (liftSection D q o T A O) := by
  constructor
  · intro s t h
    apply Subtype.ext (funext fun x => ?_)
    obtain ⟨y,hy⟩ := A.onto x.val
    let y' : Above q O := ⟨y,by change q y ∈ O; rw [hy]; exact x.property⟩
    have e := congrArg (fun f : InvariantSection D q o T A O => f.val y') h
    change T.value y (s.val ⟨q y,y'.property⟩) = T.value y (t.val ⟨q y,y'.property⟩) at e
    exact (Subtype.ext hy : (⟨q y,y'.property⟩ : O) = x) ▸ (T.value y).injective e
  · intro f
    obtain ⟨s,hs,eq⟩ := descend_exists D q o T A O op f.val f.property
    exact ⟨⟨fun x => s x.val,s,hs,fun _=>rfl⟩,Subtype.ext (LocallyConstant.ext eq)⟩

def descent (op : IsOpen O) : FlatSection D O ≃ InvariantSection D q o T A O :=
  Equiv.ofBijective _ (liftSection_bijective D q o T A O op)

end LeanK6.PeriodMaps.Sphere.Geo.SNC
end
