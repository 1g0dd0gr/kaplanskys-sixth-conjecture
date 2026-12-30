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

public import LeanK6.InvariantTensors.TensorLattice.Words.Minimum

@[expose] public section

noncomputable section
namespace LeanK6.Divisibility.SimpleWords
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.Simple LeanK6.Flag.TensorSlots LeanK6.TraceBounds.External
open LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open scoped Kronecker

attribute [local implicit_reducible] Letter.tensor Letter.empty State.contra State.sumWord
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
set_option maxRecDepth 4800

variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Ring H] [HopfAlgebra (Local p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (Local p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
    {N : ℕ}

local notation "K" => Local p

def Supported (r : NormFamily b hb) {U V} (u : Form b hb U) (v : Form b hb V)
    (a : Matrix V.V U.V K) : Prop :=
  ∃ ha : a ∈ Maps U V, 0 ≤ r u v ⟨a,ha⟩

structure Simultaneous
    (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
    (N : ℕ) (r : NormFamily b hb) : Prop where
  hN : N ≠ 0
  norm : ∀ {U V} (u : Form b hb U) (v : Form b hb V), IsNorm (ν p) (r u v)
  trace : TraceMinimum r N
  sums : SumMinimum r
  comp : ∀ {U V W} (u : Form b hb U) (v : Form b hb V) (w : Form b hb W)
    (g : Maps V W) (f : Maps U V),
    r v w g + r u v f ≤ r u w ⟨g.val * f.val,Maps.comp g.property f.property⟩
  tensor : ∀ {U V W Z} (u : Form b hb U) (v : Form b hb V)
    (w : Form b hb W) (z : Form b hb Z) (f : Maps U V) (g : Maps W Z),
    r u v f + r w z g ≤ r (u.tensor w) (v.tensor z)
      ⟨f.val ⊗ₖ g.val,Maps.tensor b hb f.property g.property⟩
  ident : ∀ {U} (u : Form b hb U), Supported r u u 1
  assoc : ∀ {U V W} (u : Form b hb U) (v : Form b hb V) (w : Form b hb W),
    Supported r ((u.tensor v).tensor w) (u.tensor (v.tensor w))
        (perm (Local p) (Equiv.prodAssoc U.V V.V W.V)) ∧
    Supported r (u.tensor (v.tensor w)) ((u.tensor v).tensor w)
        (perm (Local p) (Equiv.prodAssoc U.V V.V W.V).symm)
  lunit : ∀ {U} (u : Form b hb U),
    Supported r (.tensor .unit u) u (perm (Local p) (Equiv.punitProd U.V)) ∧
    Supported r u (.tensor .unit u) (perm (Local p) (Equiv.punitProd U.V).symm)
  runit : ∀ {U} (u : Form b hb U),
    Supported r (u.tensor .unit) u (perm (Local p) (Equiv.prodPUnit U.V)) ∧
    Supported r u (u.tensor .unit) (perm (Local p) (Equiv.prodPUnit U.V).symm)
  dunit : Supported r (.dual hs .unit) .unit (1 : Matrix Unit Unit (Local p)) ∧ Supported r .unit (.dual hs .unit) (1 : Matrix Unit Unit (Local p))
  reverse : ∀ {U V} (u : Form b hb U) (v : Form b hb V),
    Supported r ((u.tensor v).dual hs) ((v.dual hs).tensor (u.dual hs))
        (perm (Local p) (Equiv.prodComm U.V V.V)) ∧
    Supported r ((v.dual hs).tensor (u.dual hs)) ((u.tensor v).dual hs)
        (perm (Local p) (Equiv.prodComm U.V V.V).symm)
  pivot : ∀ {U} (u : Form b hb U),
    Supported r u ((u.dual hs).dual hs) (1 : Matrix U.V U.V (Local p)) ∧ Supported r ((u.dual hs).dual hs) u (1 : Matrix U.V U.V (Local p))
  braid : ∀ {U V} (u : Form b hb U) (v : Form b hb V),
    Supported r (u.tensor v) (v.tensor u) (cross U.A V.R)
  unbraid : ∀ {U V} (u : Form b hb U) (v : Form b hb V),
    Supported r (v.tensor u) (u.tensor v) (inverseCross U.A V.R (antipode (read b)))
  cup : ∀ {U} (u : Form b hb U),
    Supported r .unit ((u.dual hs).tensor u) (Duality.cup (Local p) U.V)
  cupLeft : ∀ {U} (u : Form b hb U),
    Supported r .unit (u.tensor (u.dual hs)) (Duality.cup (Local p) U.V)
  capLeft : ∀ {U} (u : Form b hb U),
    Supported r ((u.dual hs).tensor u) .unit (Duality.cap (Local p) U.V)
  cap : ∀ {U} (u : Form b hb U),
    Supported r (u.tensor (u.dual hs)) .unit (Duality.cap (Local p) U.V)

theorem simultaneous (Q : Central b hb N) (R : Q.Ribbon hs) : Simultaneous hs N Q.r where
  hN := Q.hN
  norm := Q.norm
  trace := trace_minimum Q hs
  sums := sum_minimum Q R
  comp := Q.comp
  tensor := Q.tensor
  ident := R.ident
  assoc := R.assoc
  lunit := R.lunit
  runit := R.runit
  dunit := R.dunit
  reverse := R.reverse
  pivot := R.pivot
  braid := R.braid
  unbraid := R.unbraid
  cup := R.cup
  cupLeft := R.cupLeft
  capLeft := R.capLeft
  cap := R.cap

namespace Simultaneous
variable {r : NormFamily b hb} (h : Simultaneous hs N r)

def central : Central b hb N where
  hN := h.hN
  r := r
  norm := h.norm
  gap u v e he := TraceMinimum.gap u v h.trace h.norm e he
  comp := h.comp
  tensor := h.tensor

theorem ribbon : h.central.Ribbon hs where
  ident := h.ident
  assoc := h.assoc
  lunit := h.lunit
  runit := h.runit
  dunit := h.dunit
  reverse := h.reverse
  pivot := h.pivot
  braid := h.braid
  unbraid := h.unbraid
  cup := h.cup
  cupLeft := h.cupLeft
  capLeft := h.capLeft
  cap := h.cap
  inc := by
    intro n U u i
    refine ⟨insert_maps U i,?_⟩
    change 0 ≤ r (u i) (.sum u) ⟨_,insert_maps U i⟩
    rw [h.sums.target]
    refine Finset.le_inf fun j _ => ?_
    by_cases he : j = i
    · subst j
      obtain ⟨hi,h0⟩ := h.ident (u i)
      have eq : row ⟨_,insert_maps U i⟩ i = ⟨1,hi⟩ := Subtype.ext (Site.cell_same U i)
      rwa [eq]
    have eq : row ⟨_,insert_maps U i⟩ j = 0 := Subtype.ext (Site.cell_diff U j i (Ne.symm he))
    rw [eq,(h.norm _ _).zero]
    exact le_top
  proj := by
    intro n U u i
    refine ⟨remove_maps U i,?_⟩
    change 0 ≤ r (.sum u) (u i) ⟨_,remove_maps U i⟩
    rw [h.sums.source]
    refine Finset.le_inf fun j _ => ?_
    by_cases he : j = i
    · subst j
      obtain ⟨hi,h0⟩ := h.ident (u i)
      have eq : column ⟨_,remove_maps U i⟩ i = ⟨1,hi⟩ := Subtype.ext (Site.cell_same U i)
      rwa [eq]
    have eq : column ⟨_,remove_maps U i⟩ j = 0 := Subtype.ext (Site.cell_diff U i j he)
    rw [eq,(h.norm _ _).zero]
    exact le_top

end Simultaneous

end LeanK6.Divisibility.SimpleWords
