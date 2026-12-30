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

public import LeanK6.Rigidity.PeriodMaps.Marking
public import LeanK6.Rigidity.PeriodMaps.TrivialMotion
public import LeanK6.Rigidity.PeriodMaps.EndpointTransport

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 6600

/-! A four-valent vertex of a stable ordered tree, with the four lists
of leaves of its complementary disks. All parallel transport data are
given on the uncut sphere, including the marking rotations. -/
noncomputable section
namespace LeanK6.PeriodMaps.Family
open Module TensorProduct
open LeanK6.TraceBounds.AntipodeTrace LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open Selection Unpack Atlas Pentagon InvariantIntegral Canonical
open LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar unitInterval

variable {k : Type} [Field k] [CharZero k] {J : Type*} [Ring J] [HopfAlgebra k J]
  {ι : Type} [DecidableEq ι] [Fintype ι] (C : ι → Label k J) (T : Crossing k J)
  (α : ι → ℕ) (μ : Integral k J)
  {X G : Type} [AddCommGroup X] [Module k X] [Group G]
  {r : ℕ}

local notation "B" => DiskAlg C T
local notation "χ" => diskAct C T
local notation "A₄" => multiAction C T 3
local notation "F₄" => bundles C T
local notation "W" => fun i => invSpace (Action.src (A₄) i)
local notation "π₀" => single C T
local notation "act₀" => fun p => Label.act (wordOf C p)
local notation "γ" => peripheral r (MonoidHom.id (Four.Framed r))

/-- A lift of the interval to the cover, with the two stabilizers
given by the peripheral inertia and the marking rotations. -/
structure EndpointLifts (p : Period k (Four.Framed r) (Dual k X)) (ψ : I → Dual k X) where
  space : Type
  [action : MulAction (Four.Framed r) space]
  lift : I → space
  peripheral_fix : ∀ b, γ b • lift (if b then 1 else 0) = lift (if b then 1 else 0)
  marking_fix : ∀ i, Four.rotation r i • lift 0 = lift 0
  primitive : space → Dual k X
  deck : ∀ g x, primitive (g • x) = p.act g (primitive x)
  along : ∀ t s, primitive (lift t) - primitive (lift s) = ψ t - ψ s

attribute [instance] EndpointLifts.action

/-- A constant isotropy path contributes no integral. Transport to the
second endpoint and back gives the translated affine action. -/
theorem EndpointLifts.inertia {p : Period k (Four.Framed r) (Dual k X)}
    {ψ : I → Dual k X} (s : EndpointLifts p ψ)
    {«σ» : Four.Framed r →* Module.End k X} (dual : p.T = Adjoint.dualAction «σ») :
    ∃ o, Inertia p «σ» γ (ofPrimitive ψ) o ∧
      ∀ i, p.b (Four.rotation r i) = o - p.T (Four.rotation r i) o := by
  let o := s.primitive (s.lift 0)
  have fix (g : Four.Framed r) (t : I) (h : g • s.lift t = s.lift t) :
      p.b g = s.primitive (s.lift t) - p.T g (s.primitive (s.lift t)) := by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact (s.deck g (s.lift t)).symm.trans (congrArg s.primitive h)
  refine ⟨o, ?_, fun i => fix _ 0 (s.marking_fix i)⟩
  intro b z x
  let t : I := if b then 1 else 0
  have end_value : s.primitive (s.lift t) = Atlas.Form.read (ofPrimitive ψ) (toward b) + o := by
    rw [ofPrimitive_read, ← s.along]
    exact (sub_add_cancel _ _).symm
  have eq := fix (γ b) t (s.peripheral_fix b)
  rw [end_value, dual] at eq
  rw [around_apply, eq] <;> rfl

variable (d : Complementary (multiAction C T 3) r) (q : Period k G (Dual k X))

variable (motion : ∀ e a b c : List ι, hits C T 3 α (e,a,b,c) →
  MotionAt C T e a b c r (d.p (e,a,b,c)))

structure RawVertex where
  e : List ι
  a : List ι
  b : List ι
  c : List ι
  ordered : hits C T 3 α (e,a,b,c)
  iden : Uncut q (d.p (e,a,b,c)) (motion e a b c ordered).«σ»
  endpoint : EndpointLifts (d.p (e,a,b,c)) (fun t => d.values t (e,a,b,c))

variable (ht : diskAct C T T.curl = 1)

include ht in
theorem RawVertex.slice (v : RawVertex C T α d q motion) :
    ∃ s : IntervalSlice χ T (descended C T 3 μ d) r q, ∀ x, onFour C T α (s.a x) := by
  let M := motion v.e v.a v.b v.c v.ordered
  let i : (F₄).index := (v.e, v.a, v.b, v.c)
  let a := ((F₄).q i).comp ((invSpace ((A₄).src i)).subtype.comp v.iden.a.toLinearMap)
  let ψ : I → Dual k (W i) := fun t => d.values t i
  have h (x : X) : onFour C T α (a x) := row_onFour C T α i v.ordered (v.iden.a x)
  have ep (b : Bool) : peripheral r v.iden.f b = v.iden.f (γ b) := by cases b <;> rfl
  refine ⟨{
    ρ := v.iden.ρ
    dual := v.iden.dual
    f := v.iden.f
    onto := v.iden.onto
    a := a
    mark := ?_
    fixed := fun x => (h x).1
    turns := ?_
    charts := I
    F := v.iden.form ψ
    iso := ?_
    trace := ?_ }, h⟩
  · intro j x
    change (F₄).q i (v.iden.a (v.iden.ρ (v.iden.f (Four.rotation r j)) x)).val =
      (F₄).q i (v.iden.a x).val
    rw [v.iden.flat, M.twist]
    exact frameSlot_fixed C T ht 3 i j.val _
  · intro b x
    change (F₄).q i (v.iden.a (v.iden.ρ (peripheral r v.iden.f b) x)).val =
      actAt χ T b ((F₄).q i (v.iden.a x).val)
    rw [ep, v.iden.flat, M.turns]
    exact cast4_turn χ T (act₀ v.e) (act₀ v.a) (act₀ v.b)
      (π₀ v.e) (π₀ v.a) (π₀ v.b) (π₀ v.c)
      (single_equiv C T v.e) (single_equiv C T v.a) (single_equiv C T v.b)
      b (v.iden.a x).val
  · obtain ⟨o, ho, hm⟩ := v.endpoint.inertia M.dual
    exact ⟨o.comp v.iden.a.toLinearMap + v.iden.offset,
      v.iden.inertia ψ γ (peripheral r v.iden.f) ep o ho,
      fun j => v.iden.origin M.dual _ o (hm j)⟩
  · intro x t l l' _ _
    apply Filter.Eventually.of_forall
    intro s
    change ((descended C T 3 μ d).g l (standard s)).toAdd ((F₄).q i (v.iden.a x).val) -
        ((descended C T 3 μ d).g l (standard t)).toAdd ((F₄).q i (v.iden.a x).val) =
      onRow C T 3 d i (v.iden.a x) (standard s) - onRow C T 3 d i (v.iden.a x) (standard t)
    rw [descended_at, descended_at]

end LeanK6.PeriodMaps.Family
