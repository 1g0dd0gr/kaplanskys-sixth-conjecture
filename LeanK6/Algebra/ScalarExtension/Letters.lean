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

public import LeanK6.TensorNorms.SimpleObjects.Concrete
public import LeanK6.InvariantTensors.StructureConstants.Extend

/-! # Extending the central letters along the given map of Hopf tables -/
@[expose] public section
noncomputable section
namespace LeanK6.ChangeField
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Simple LeanK6.Structure

variable {k E ι : Type} [Field k] [Field E] (φ : k →+* E)
    [Fintype ι] {t : Table ι} {x : Slot ι → k} {y : Slot ι → E} (h : φ ∘ x = y)
    {V : Type} [Fintype V] [DecidableEq V]

def act (R : Action t k V) : Action t E V where
  mat i := (R.mat i).map φ
  unit := by
    have hu := congrArg (fun M => M.map φ) R.unit
    simpa only [send_sum,send_smul,map_natCast,send_one] using hu
  mul i j := by
    have hm := congrArg (fun M => M.map φ) (R.mul i j)
    simpa only [Matrix.map_mul,send_sum,send_smul,map_natCast] using hm

theorem comul_ext (h : φ ∘ x = y) (a c d : ι) :
    φ (comul x a c d) = comul y a c d := congrFun h (.inl (a,c,d))
theorem counit_ext (h : φ ∘ x = y) (a : ι) :
    φ (counit x a) = counit y a := congrFun h (.inr (.inl a))
theorem antipode_ext (h : φ ∘ x = y) (a c : ι) :
    φ (antipode x a c) = antipode y a c := congrFun h (.inr (.inr (a,c)))

def coact (h : φ ∘ x = y) (A : Coaction x V) : Coaction y V where
  mat i := (A.mat i).map φ
  counital := by
    have hu := congrArg (fun M => M.map φ) A.counital
    simpa only [send_sum,send_smul,counit_ext φ h,send_one] using hu
  coassoc i j := by
    have hm := congrArg (fun M => M.map φ) (A.coassoc i j)
    simpa only [Matrix.map_mul,send_sum,send_smul,comul_ext φ h] using hm

def send (h : φ ∘ x = y) (U : Letter.{0} t x) : Letter.{0} t y where
  V := U.V
  R := act φ U.R
  A := coact φ h U.A
  compatible := by
    intro a c
    have hm := congrArg (fun M => M.map φ) (U.compatible a c)
    simp only [Matrix.map_mul,send_sum,send_smul,map_mul,map_natCast,comul_ext φ h] at hm
    exact hm

variable {X Y : Letter.{0} t x}

theorem send_mem (h : φ ∘ x = y) {f : Matrix Y.V X.V k} (hf : f ∈ Maps X Y) :
    f.map φ ∈ Maps (send φ h X) (send φ h Y) := by
  constructor
  · intro a
    have he := congrArg (fun M => M.map φ) (hf.1 a)
    simp only [Matrix.map_mul] at he
    exact he
  · intro a
    have he := congrArg (fun M => M.map φ) (hf.2 a)
    simp only [Matrix.map_mul] at he
    exact he

def sendIso (h : φ ∘ x = y) (q : Iso X Y) : Iso (send φ h X) (send φ h Y) where
  f := q.f.map φ
  g := q.g.map φ
  hf := send_mem φ h q.hf
  hg := send_mem φ h q.hg
  fg := by
    have he := congrArg (fun M => M.map φ) q.fg
    simp only [Matrix.map_mul,send_one] at he
    exact he
  gf := by
    have he := congrArg (fun M => M.map φ) q.gf
    simp only [Matrix.map_mul,send_one] at he
    exact he

variable {S : Type} [Fintype S] {L : S → Letter.{0} t x}

def sendDecomp (h : φ ∘ x = y) (P : Decomp L X) :
    Decomp (fun a => send φ h (L a)) (send φ h X) where
  n := P.n
  u a i := (P.u a i).map φ
  p a i := (P.p a i).map φ
  hu a i := send_mem φ h (P.hu a i)
  hp a i := send_mem φ h (P.hp a i)
  dual a i j := by
    have he := congrArg (fun M => M.map φ) (P.dual a i j)
    simp only [Matrix.map_mul] at he
    by_cases hij : i = j
    · simp only [ite_eq_left hij,send_one] at he ⊢
      exact he
    · simp only [ite_eq_right hij,send_zero] at he ⊢
      exact he
  complete := by
    have he := congrArg (fun M => M.map φ) P.complete
    simp only [Matrix.map_mul,send_sum,send_one] at he
    exact he

end LeanK6.ChangeField
