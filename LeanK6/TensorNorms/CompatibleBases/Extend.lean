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

public import LeanK6.TensorNorms.TensorTrees.Tags
public import LeanK6.TensorNorms.SimpleObjects.Package
public import LeanK6.InvariantTensors.StructureConstants.Extend
public import LeanK6.Algebra.ScalarExtension.OfMap
public import LeanK6.Algebra.ScalarExtension.Maps

/-!
# Extension of the tree decomposition and change of basis by a limiting gauge
-/
@[expose] public section
noncomputable section
namespace LeanK6.Simple.Data
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Module Matrix
open LeanK6.ChangeField LeanK6.Tree LeanK6.Structure LeanK6.Rigidity LeanK6.Fusion
open LeanK6.IntegralTensors.Orbit LeanK6.Flag.TensorSlots
open scoped Kronecker
attribute [local implicit_reducible] Letter.tensor Letter.empty State.contra send
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 180000
set_option maxRecDepth 4500

variable {k E H J ι S : Type} [Field k] [CharZero k] [Field E] [CharZero E] [IsAlgClosed E]
    [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [Ring H] [HopfAlgebra k H] [Ring J] [HopfAlgebra E J]
    {t : Table ι} {b : Basis ι k H} {c : Basis ι E J}
    {hb : Fits b t} {hc : Fits c t}
    {hs : Function.Involutive (HopfAlgebra.antipode k (A := H))}
    {hs' : Function.Involutive (HopfAlgebra.antipode E (A := J))}
    (T : Data b hb hs S) (φ : k →+* E) (h : φ ∘ read b = read c)
    (legal : Legal c hc hs') (g : GaugeIndex T.rules.n → E) (hg : IsGauge T.rules.n g)

abbrev changedLabels (a : S) := send φ h (T.L a)

def extendedSetup : Setup hc hs' (T.changedLabels φ h) T.shape T.rules where
  legal := legal
  family := complete_of_map φ hb hc hs' h T.family
  inv := T.star_star
  eta := unitIso hb hc φ h T.eta
  q a := dualIso hb hc hs hs' φ h (T.q a)
  tri := (extendTrivalent φ T.trivalent).rebase g hg
  hu a c₀ d i := by
    change (∑ j, mats T.rules.n g false (a,c₀,d) j i • ((T.decomp a c₀).u d j).map φ) ∈ _
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (to_tensor hb hc φ h ((T.decomp a c₀).hu d j))
  hp a c₀ d i := by
    change (∑ j, mats T.rules.n g true (a,c₀,d) i j • ((T.decomp a c₀).p d j).map φ) ∈ _
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (from_tensor hb hc φ h ((T.decomp a c₀).hp d j))
  z := fun _ => 1

theorem send_perm {A B : Type} [DecidableEq B] (e : A ≃ B) :
    (perm k e).map φ = perm E e := by
  ext i j
  simp [perm,apply_ite φ]

theorem send_cap (A : Type) [DecidableEq A] :
    (Duality.cap k A).map φ = Duality.cap E A := by
  ext i j
  simp [Duality.cap,Matrix.one_apply,apply_ite φ]

theorem send_cup (A : Type) [DecidableEq A] :
    (Duality.cup k A).map φ = Duality.cup E A := by
  ext i j
  simp [Duality.cup,Duality.cap,Matrix.one_apply,apply_ite φ]

end LeanK6.Simple.Data
