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

public import LeanK6.TensorNorms.SimpleObjects.References
public import LeanK6.TensorNorms.SimpleObjects.Trees
public import LeanK6.InvariantTensors.StructureConstants.Encode

/-! # Unit comparisons and chosen cups and caps on the representatives -/
@[expose] public section
noncomputable section
namespace LeanK6.Simple
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Fusion LeanK6.Rigidity LeanK6.Structure LeanK6.Flag.TensorSlots
open scoped Kronecker
attribute [local implicit_reducible] Letter.tensor Letter.empty State.contra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

section
variable {K A B : Type} [Field K] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem perm_cancel (K : Type) [Field K] (e : A ≃ B) :
    perm K e * perm K e.symm = 1 := by
  exact perm_symm K e.symm

theorem close_simple (K A : Type) [Field K] [Fintype A] [DecidableEq A] :
    Duality.cap K A * Duality.cup K A = (Fintype.card A : K) • (1 : Matrix Unit Unit K) := by
  ext i j
  simp [Matrix.mul_apply,Duality.cap,Duality.cup,Fintype.sum_prod_type,Matrix.one_apply,Function.swap]

end

namespace Data

variable {K H ι S : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} {hb : Fits b t}
    {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
    [Fintype S] [DecidableEq S] (T : Data b hb hs S)

def eta : Iso (T.L T.e) (unit b hb) := by
  rw [T.unit_eq]
  exact Iso.refl _

abbrev srcOf (l : Label S) := T.L l.2.2
abbrev tgtOf (l : Label S) := T.pair l.1 l.2.1
abbrev Column (l : Label S) := Matrix (T.tgtOf l).V (T.srcOf l).V K
abbrev Row (l : Label S) := Matrix (T.srcOf l).V (T.tgtOf l).V K

abbrev eout : Matrix Unit (T.V T.e) K := T.eta.f
abbrev ein : Matrix (T.V T.e) Unit K := T.eta.g
abbrev qout (a : S) : Matrix (T.V a) (T.V (T.star a)) K := (T.q a).f
abbrev qin (a : S) : Matrix (T.V (T.star a)) (T.V a) K := (T.q a).g

theorem eta_fg : T.eout * T.ein = 1 := T.eta.fg
theorem eta_gf : T.ein * T.eout = 1 := T.eta.gf
theorem q_fg (a : S) : T.qout a * T.qin a = 1 := (T.q a).fg

def up : (m : Mark S) → T.Column (T.shape.label m)
  | .left a => (T.ein ⊗ₖ (1 : Matrix (T.V a) (T.V a) K)) * perm K (Equiv.punitProd (T.V a)).symm
  | .right a => ((1 : Matrix (T.V a) (T.V a) K) ⊗ₖ T.ein) * perm K (Equiv.prodPUnit (T.V a)).symm
  | .cup a => ((1 : Matrix (T.V a) (T.V a) K) ⊗ₖ T.qin a) * Duality.cup K (T.V a) * T.eout
  | .opposite a => (T.qin a ⊗ₖ (1 : Matrix (T.V a) (T.V a) K)) * Duality.cup K (T.V a) * T.eout

def down : (m : Mark S) → T.Row (T.shape.label m)
  | .left a => perm K (Equiv.punitProd (T.V a)) * (T.eout ⊗ₖ (1 : Matrix (T.V a) (T.V a) K))
  | .right a => perm K (Equiv.prodPUnit (T.V a)) * ((1 : Matrix (T.V a) (T.V a) K) ⊗ₖ T.eout)
  | .cup a => T.ein * Duality.cap K (T.V a) * ((1 : Matrix (T.V a) (T.V a) K) ⊗ₖ T.qout a)
  | .opposite a => T.ein * Duality.cap K (T.V a) * (T.qout a ⊗ₖ (1 : Matrix (T.V a) (T.V a) K))

theorem up_mem (m : Mark S) : T.up m ∈ Maps (T.srcOf (T.shape.label m)) (T.tgtOf (T.shape.label m)) := by
  cases m with
  | left a =>
    exact Maps.comp (Maps.tensor b hb T.eta.hg (Maps.ident (T.L a)))
      (T.legal (.lunitInv (.atom (T.L a))))
  | right a =>
    exact Maps.comp (Maps.tensor b hb (Maps.ident (T.L a)) T.eta.hg)
      (T.legal (.runitInv (.atom (T.L a))))
  | cup a =>
    exact Maps.comp (Maps.comp (Maps.tensor b hb (Maps.ident (T.L a)) (T.q a).hg)
      (T.legal (.cupLeft (.atom (T.L a))))) T.eta.hf
  | opposite a =>
    exact Maps.comp (Maps.comp (Maps.tensor b hb (T.q a).hg (Maps.ident (T.L a)))
      (T.legal (.cup (.atom (T.L a))))) T.eta.hf

theorem down_mem (m : Mark S) : T.down m ∈ Maps (T.tgtOf (T.shape.label m)) (T.srcOf (T.shape.label m)) := by
  cases m with
  | left a =>
    exact Maps.comp (T.legal (.lunit (.atom (T.L a))))
      (Maps.tensor b hb T.eta.hf (Maps.ident (T.L a)))
  | right a =>
    exact Maps.comp (T.legal (.runit (.atom (T.L a))))
      (Maps.tensor b hb (Maps.ident (T.L a)) T.eta.hf)
  | cup a =>
    exact Maps.comp (Maps.comp T.eta.hg (T.legal (.cap (.atom (T.L a)))))
      (Maps.tensor b hb (Maps.ident (T.L a)) (T.q a).hf)
  | opposite a =>
    exact Maps.comp (Maps.comp T.eta.hg (T.legal (.capLeft (.atom (T.L a)))))
      (Maps.tensor b hb (T.q a).hf (Maps.ident (T.L a)))

def loop : Mark S → ℕ
  | .left _ | .right _ => 1
  | .cup a | .opposite a => T.d a

theorem loop_pos (m : Mark S) : 0 < T.loop m := by
  cases m with
  | left | right => exact Nat.one_pos
  | cup a | opposite a => exact T.pos a

theorem loop_value (m : Mark S) : T.down m * T.up m = (T.loop m : K) • 1 := by
  cases m with
  | left a | right a =>
    rw [down,up,loop,Nat.cast_one,one_smul,Matrix.mul_assoc,← Matrix.mul_assoc (_ ⊗ₖ _),
      ← Matrix.mul_kronecker_mul,T.eta_fg,Matrix.one_mul,one_kronecker_one,Matrix.one_mul,
      perm_cancel]
  | cup a | opposite a =>
    rw [down,up,loop,Matrix.mul_assoc,Matrix.mul_assoc (_ ⊗ₖ _),← Matrix.mul_assoc (_ ⊗ₖ _),
      ← Matrix.mul_kronecker_mul,T.q_fg,Matrix.one_mul,one_kronecker_one,Matrix.one_mul,
      Matrix.mul_assoc T.eta.g,← Matrix.mul_assoc (Duality.cap _ _),close_simple,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_smul,T.eta_gf]
    rfl

end Data
end LeanK6.Simple
