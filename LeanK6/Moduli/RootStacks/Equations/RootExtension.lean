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

public import LeanK6.Moduli.RootStacks.Equations.Reduction
public import LeanK6.Moduli.RootStacks.Equations.Valuative

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
variable {m r : ℕ} {T : Tree m}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

variable {K : Type} [Field K] [Algebra ℂ K] {U : Tree m} [NeZero r]

namespace Slice

omit [Algebra ℂ K] in
theorem extend_roots (O : ValuationSubring K) (x : Slice U r K) (p : Coarse U O)
    (h : x.base = p.push (algebraMap O K)) : ∃ y : Slice U r O, y.push (algebraMap O K) = x := by
  have e (V : U.Node) : x.root V ^ r = algebraMap O K (p.normal V) :=
    congrFun (congrArg Coarse.normal h) V
  choose b hb using fun V => root_in O _ _ (e V)
  have g (V : U.Node) : b V ^ r = p.normal V := by
    have eq : algebraMap O K (b V ^ r) = algebraMap O K (p.normal V) := by
      rw [map_pow,hb,e]
    exact Subtype.ext eq
  exact ⟨⟨p.shape,b,by rw [funext g]; exact p.admissible⟩,Slice.ext
    (congrArg Coarse.shape h.symm) (funext hb)⟩

variable [IsAlgClosed K]

omit [Algebra ℂ K] in
theorem unit_root (u : Kˣ) : ∃ v : Kˣ, v ^ r = u := by
  obtain ⟨z,e⟩ := IsAlgClosed.exists_pow_nat_eq (u : K) (NeZero.pos r)
  have h : IsUnit z := (isUnit_pow_iff (NeZero.ne r)).mp (by rw [e]; exact u.isUnit)
  exact ⟨h.unit,Units.ext ((Units.val_pow_eq_pow_val _ _).trans e)⟩

variable [Fact (2 ≤ m)]

theorem extend (O : ValuationSubring K) (x : Slice T r K) :
    ∃ (i : TreeIndex m) (y : Slice (tree i) r O), Nonempty (Arrow x (y.push (algebraMap O K))) := by
  obtain ⟨i,o⟩ := Special.exists_adapted x.base O
  obtain ⟨p,h⟩ := o.extend
  choose b hb using fun k : Port (tree i) =>
    unit_root (r:=r) (x.base.link Fact.out h.meets (port _ k))
  let v : Choices x (tree i) := ⟨h.meets,b,hb⟩
  obtain ⟨y,e⟩ := extend_roots O v.target p (v.target_base.trans h.eq.symm)
  exact ⟨i,y,e.symm ▸ ⟨v.arrow⟩⟩

end Slice

end LeanK6.Divisibility.RootAlgebra
end
