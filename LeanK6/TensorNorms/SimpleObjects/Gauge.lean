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

public import LeanK6.TensorNorms.SimpleObjects.Trees
public import LeanK6.InvariantTensors.FusionRules.Rebase
public import LeanK6.TensorNorms.FiniteSubsets.Basis

/-! # Gauges taking the original trivalent inclusions to specified bases -/
@[expose] public section
noncomputable section
namespace LeanK6.Simple
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Fusion LeanK6.Rigidity LeanK6.IntegralTensors.Orbit LeanK6.Exhaust
attribute [local implicit_reducible] Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable {K X : Type} [Field K] [AddCommGroup X] [Module K X] {m : ℕ}

def basisChange (A B : Basis (Fin m) K X) : Change m K where
  mat b := if b then LinearMap.toMatrix A B LinearMap.id else LinearMap.toMatrix B A LinearMap.id
  inv b := by
    cases b <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,
      ← LinearMap.toMatrix_comp,LinearMap.id_comp,LinearMap.toMatrix_id]

theorem basisChange_cols (A B : Basis (Fin m) K X) (i : Fin m) :
    ∑ j, (basisChange A B).mat false j i • A j = B i := by
  change ∑ j, LinearMap.toMatrix B A LinearMap.id j i • A j = B i
  simp only [LinearMap.toMatrix_apply,LinearMap.id_apply,Basis.sum_repr]

end

variable {K H ι S : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} {hb : Fits b t}
    {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
    [Fintype S] [DecidableEq S] [CharZero K]

namespace Data
variable (T : Data b hb hs S)

abbrev Tris := ∀ a c d : S, Basis (Fin (T.n (a,c,d))) K (Maps (T.L d) (T.pair a c))

def original : T.Tris := fun a c d =>
  Basis.ofEquivFun ((T.decomp a c).colEquiv T.family d)

theorem original_apply (a c d : S) (j : Fin (T.n (a,c,d))) :
    T.original a c d j = (T.decomp a c).incl d j := by
  apply (T.original a c d).repr.injective
  ext i
  rw [Basis.repr_self_apply]
  change (if j = i then (1 : K) else 0) = (T.decomp a c).colCoord T.family d ((T.decomp a c).incl d j) i
  rw [(T.decomp a c).col_self T.family]
  by_cases h : j = i
  · subst j; simp
  · simp [h,Ne.symm h]

def gauge (A : T.Tris) : GaugeIndex T.rules.n → K :=
  fun g => (basisChange (T.original g.1.1 g.1.2.1 g.1.2.2)
    (A g.1.1 g.1.2.1 g.1.2.2)).mat g.2.1 g.2.2.1 g.2.2.2

theorem gauge_valid (A : T.Tris) : IsGauge T.rules.n (T.gauge A) :=
  fun ⟨a,c,d⟩ => (basisChange (T.original a c d) (A a c d)).inv

def inBasis (A : T.Tris) : Trivalent T.rules T.V K :=
  T.trivalent.rebase (T.gauge A) (T.gauge_valid A)

theorem inBasis_u (A : T.Tris) (a c d : S) (i : Fin (T.n (a,c,d))) :
    (T.inBasis A).u a c d i = (A a c d i).val := by
  have he := congrArg Subtype.val (basisChange_cols (T.original a c d) (A a c d) i)
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,T.original_apply] at he
  exact he

theorem inBasis_p_mem (A : T.Tris) (a c d : S) (i : Fin (T.n (a,c,d))) :
    (T.inBasis A).p a c d i ∈ Maps (T.pair a c) (T.L d) := by
  unfold inBasis Trivalent.rebase
  change ∑ j, mats T.rules.n (T.gauge A) true (a,c,d) i j • (T.decomp a c).p d j ∈ _
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ((T.decomp a c).hp d j)

end Data
end LeanK6.Simple
