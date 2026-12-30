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
public import LeanK6.TensorNorms.FusionCategories.Simples

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500

namespace LeanK6.Divisibility.General
open CategoryTheory MonoidalCategory Matrix Module
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.IntegralTensors.RegularMeridian LeanK6.Statements.Fusion
open scoped Kronecker

variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
  {t : Table ι} (b : Basis ι K H) (hb : Fits b t)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))

open CategoryTheory.Limits LeanK6.Flag.TensorSlots

attribute [local implicit_reducible] Letter.tensor Letter.empty State.contra State.sumWord

abbrev Words (t : Table ι) (b : Basis ι K H) := Expression (Symbol t (read b))
abbrev PresentedWord := Σ U, Form b hb U

def readSymbol (a : Symbol t (read b)) : Form b hb a.letter :=
  match a.factors with
  | none => .atom a.letter
  | some (l,r) => .box a.letter l r

def realize : Words t b → PresentedWord b hb
  | .atom a => ⟨a.letter, readSymbol b hb a⟩
  | .unit => ⟨_,.unit⟩
  | .tensor u v => ⟨_,.tensor (realize u).2 (realize v).2⟩
  | .dual u => ⟨_,.dual hs (realize u).2⟩
  | .sum u => ⟨_,.sum fun i => (realize (u i)).2⟩

variable {S : Type} [Fintype S] {A : S → Letter.{0} t (read b)}
  (hA : Simple.Family A) [HasFiniteBiproducts (Center (RepCat K H))]
  (D : TwoSided (Center (RepCat K H)))

local notation "T" => simples b hb hs hA
local notation "C" => F K H
local notation "obj" => realize b hb hs

def chart : (w : Words t b) →
    Simple.Iso (img b hb C ((T).word D w)) (obj w).1
  | .atom a => centerIso b hb hs a.letter
  | .unit => isoU
  | .tensor u v => isoT (chart u) (chart v)
  | .dual u => D.isoD hs (chart u)
  | .sum u => isoS fun i => chart (u i)

def present : {U : Letter.{0} t (read b)} → Form b hb U →
    Model (hb := hb) T D C U
  | _, .atom U => ⟨.atom ⟨U,none⟩, centerIso b hb hs U⟩
  | _, .box U l r => ⟨.atom ⟨U,some (l,r)⟩, centerIso b hb hs U⟩
  | _, .unit => ⟨.unit,isoU⟩
  | _, .tensor u v => (present u).tensor (present v)
  | _, .dual _ u => (present u).dual hs
  | _, .sum u => Model.sum fun i => present (u i)

local notation "model" => present b hb hs hA D

theorem present_realize (w : Words t b) :
    model (obj w).2 = ⟨w,chart b hb hs hA D w⟩ := by
  induction w with
  | atom a =>
    rcases a with ⟨U,_ | ⟨l,r⟩⟩ <;> rfl
  | unit => rfl
  | tensor u v hu hv =>
    change (model (obj u).2).tensor (model (obj v).2) = _
    rw [hu,hv]; rfl
  | dual u h =>
    change (model (obj u).2).dual hs = _
    rw [h]; rfl
  | sum u ih =>
    change Model.sum (fun i => model (obj (u i)).2) = _
    rw [funext ih]; rfl

theorem realize_present {U : Letter.{0} t (read b)} (u : Form b hb U) :
    obj (model u).word = ⟨U,u⟩ := by
  induction u with
  | atom _ | box _ _ _ | unit => rfl
  | tensor u v hu hv =>
    exact congrArg₂ (fun x y : PresentedWord b hb =>
      (⟨_,x.2.tensor y.2⟩ : PresentedWord b hb)) hu hv
  | dual _ u hu =>
    exact congrArg (fun x : PresentedWord b hb => (⟨_,x.2.dual hs⟩ : PresentedWord b hb)) hu
  | @sum n _ u hu =>
    exact congrArg (fun x : Fin n → PresentedWord b hb =>
      (⟨_,.sum fun i => (x i).2⟩ : PresentedWord b hb)) (funext hu)

def presentation : Words t b ≃ PresentedWord b hb where
  toFun := obj
  invFun x := (model x.2).word
  left_inv w := congrArg Model.word (present_realize b hb hs hA D w)
  right_inv x := realize_present b hb hs hA D x.2

end LeanK6.Divisibility.General
