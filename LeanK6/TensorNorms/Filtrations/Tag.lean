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

public import LeanK6.TensorNorms.Filtrations.Closure
public import LeanK6.TensorNorms.Filtrations.Cells

@[expose] public section

/-! # Binary sums of word labels and exact matrix inclusions. -/
noncomputable section
namespace LeanK6.TraceBounds.Stage
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ultra LeanK6.Orthogonal
open LeanK6.Flag.TensorSlots
open LeanK6.PartialTrace
open scoped TensorProduct Kronecker
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 95000
set_option maxRecDepth 5000
variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra (Local p) H] {b : Basis ι (Local p) H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {M : Forgotten b hb} (R : M.Ribbon hs)

local notation "K" => Local p

structure Tag (b : Basis ι K H) (hb : Fits b t) where
  obj : Letter.{0} t (read b)
  form : Form b hb obj

namespace Tag
abbrev V (U : Tag b hb) := U.obj.V
abbrev act (U : Tag b hb) := U.obj.R
def unit (b : Basis ι K H) (hb : Fits b t) : Tag b hb := ⟨_,.unit⟩
def prod (U V : Tag b hb) : Tag b hb := ⟨_,U.form.tensor V.form⟩

variable (U W : Tag b hb)

def pair : Fin 2 → Tag b hb := ![U,W]

def direct : Tag b hb :=
  ⟨_,.sum (fun i : Fin 2 => (pair U W i).form)⟩

def iL : Matrix (U.direct W).V U.V K := insertCell (fun j => (pair U W j).obj) 0
def iR : Matrix (U.direct W).V W.V K := insertCell (fun j => (pair U W j).obj) 1
def pL : Matrix U.V (U.direct W).V K := removeCell (fun j => (pair U W j).obj) 0
def pR : Matrix W.V (U.direct W).V K := removeCell (fun j => (pair U W j).obj) 1

theorem pL_iL : U.pL W * U.iL W = 1 :=
  Site.cell_same (fun j => (pair U W j).obj) 0

theorem pR_iR : U.pR W * U.iR W = 1 :=
  Site.cell_same (fun j => (pair U W j).obj) 1

theorem pL_iR : U.pL W * U.iR W = 0 :=
  Site.cell_diff (fun j => (pair U W j).obj) 0 1 (by decide)

theorem pR_iL : U.pR W * U.iL W = 0 :=
  Site.cell_diff (fun j => (pair U W j).obj) 1 0 (by decide)

include R in
theorem leftIn : M.Support U.form (U.direct W).form (U.iL W) :=
  R.inc (fun j => (pair U W j).form) 0
include R in
theorem rightIn : M.Support W.form (U.direct W).form (U.iR W) :=
  R.inc (fun j => (pair U W j).form) 1
include R in
theorem leftOut : M.Support (U.direct W).form U.form (U.pL W) :=
  R.proj (fun j => (pair U W j).form) 0
include R in
theorem rightOut : M.Support (U.direct W).form W.form (U.pR W) :=
  R.proj (fun j => (pair U W j).form) 1

end Tag

variable {U V W : Tag b hb}
    {F G : Matrix V.V U.V (Local p)} {J : Matrix W.V V.V (Local p)} {r s : Value}

def Bound (M : Forgotten b hb) (U V : Tag b hb) (F : Matrix V.V U.V K) (r : Value) :=
  M.Cost U.form V.form F r

namespace Bound

theorem good (f : Bound M U V F r) : State.good U.act V.act F := f.choose

theorem trans (j : Bound M V W J s) (f : Bound M U V F r) :
    Bound M U W (J * F) (s+r) := Forgotten.Cost.comp j f

theorem after (j : Bound M V W J 0) (f : Bound M U V F r) :
    Bound M U W (J * F) r := Forgotten.Cost.post f j

theorem before (j : Bound M V W J s) (f : Bound M U V F 0) :
    Bound M U W (J * F) s := Forgotten.Cost.pre j f

include R in
theorem amplify (X : Tag b hb) (f : Bound M U V F r) :
    Bound M (X.prod U) (X.prod V) ((1 : Matrix X.V X.V K) ⊗ₖ F) r :=
  Forgotten.Cost.left f (R.ident X.form)

theorem add (f : Bound M U V F r) (g : Bound M U V G r) : Bound M U V (F + G) r := by
  have hf := f.choose
  have h := f.choose_spec
  have hg := g.choose
  have k := g.choose_spec
  exact ⟨(arrows U.act V.act).add_mem hf hg,(le_min h k).trans ((M.norm U.form V.form).add ⟨F,hf⟩ ⟨G,hg⟩)⟩

theorem scale (k : K) (f : Bound M U V F r) : Bound M U V (k • F) (ν p k + r) := by
  have hf := f.choose
  have h := f.choose_spec
  refine ⟨(arrows U.act V.act).smul_mem k hf,?_⟩
  exact (add_le_add le_rfl h).trans_eq ((M.norm U.form V.form).smul k ⟨F,hf⟩).symm

theorem zero (M : Forgotten b hb) (U V : Tag b hb) (r : Value) : Bound M U V 0 r :=
  ⟨(arrows U.act V.act).zero_mem,le_top.trans_eq (M.norm U.form V.form).zero.symm⟩

theorem weaken (f : Bound M U V F r) (h : s ≤ r) : Bound M U V F s :=
  ⟨f.choose,h.trans f.choose_spec⟩

end Bound

end LeanK6.TraceBounds.Stage
