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

public import LeanK6.Rigidity.Cohomology.Atlas.Grid
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Transport on the fundamental group with categorical composition, opposite to traversal
order.
-/
noncomputable section
open Set Filter Topology
open scoped unitInterval
namespace LeanK6.PeriodMaps.Atlas

variable {X G J : Type*} [TopologicalSpace X] [Group G]


namespace PathClasses
attribute [local instance] Path.Homotopic.setoid
variable {x : X}

def loop (p : Path x x) : FundamentalGroup X x :=
  FundamentalGroup.fromPath (X := TopCat.of X) (x := x) ⟦p⟧

theorem onto (g : FundamentalGroup X x) : ∃ p, loop p = g := by
  obtain ⟨p,hp⟩ := Quotient.exists_rep (show Path.Homotopic.Quotient x x from g.asHom)
  exact ⟨p,CategoryTheory.End.ext hp⟩

theorem refl (x : X) : loop (Path.refl x) = 1 := rfl

theorem trans (p q : Path x x) : loop (p.trans q) = loop q * loop p :=
  rfl

theorem hom {p q : Path x x} (h : p.Homotopy q) : loop p = loop q :=
  CategoryTheory.End.ext (show (⟦p⟧ : Path.Homotopic.Quotient x x) = ⟦q⟧ from
    Quotient.sound ⟨h⟩)

theorem symm (p : Path x x) : loop p.symm = (loop p)⁻¹ := by
  have eq := hom (Path.Homotopy.reflTransSymm p)
  rw [trans,refl] at eq
  exact eq_inv_of_mul_eq_one_left eq.symm
end PathClasses

namespace Charts

variable (D : Charts X G J) {x y z : X}

def firstHalf (t : I) : I := ⟨t.val/2,by
  constructor <;> linarith [t.property.1,t.property.2]⟩

def lastHalf (t : I) : I := ⟨(t.val+1)/2,by
  constructor <;> linarith [t.property.1,t.property.2]⟩

theorem left_eval (p : Path x y) (q : Path y z) (t : I) :
    p.trans q (firstHalf t) = p t := by
  rw [Path.trans_apply,dite_eq_left (show (firstHalf t).val ≤ 1/2 by
    unfold firstHalf; dsimp; linarith [t.property.2])]
  congr 1
  apply Subtype.ext
  change (2 : ℝ)*(t.val/2) = t.val
  ring

theorem right_eval (p : Path x y) (q : Path y z) (t : I) :
    p.trans q (lastHalf t) = q t := by
  by_cases h : t = 0
  · subst t
    rw [show lastHalf 0 = firstHalf 1 by apply Subtype.ext; norm_num [lastHalf,firstHalf],
      left_eval,p.target,q.source]
  · have ht : (0 : ℝ) < t.val := lt_of_le_of_ne t.property.1 (fun e => h (Subtype.ext e.symm))
    rw [Path.trans_apply,dite_eq_right (show ¬(lastHalf t).val ≤ 1/2 by
      change ¬(t.val+1)/2 ≤ 1/2; linarith)]
    congr 1
    apply Subtype.ext
    change (2 : ℝ)*((t.val+1)/2) - 1 = t.val
    ring

theorem read_trans (p : Path x y) (q : Path y z) :
    D.T (p.trans q) = D.T p * D.T q := by
  have l := (D.reads p).reparam firstHalf (by unfold firstHalf; fun_prop)
    (fun a b h => div_le_div_of_nonneg_right (show a.val ≤ b.val from h) (by norm_num))
    (left_eval p q)
  have r := (D.reads q).reparam lastHalf (by unfold lastHalf; fun_prop)
    (fun a b h => by
      change (a.val+1)/2 ≤ (b.val+1)/2
      linarith [show a.val ≤ b.val from h]) (right_eval p q)
  rw [show firstHalf 0 = 0 by apply Subtype.ext; norm_num [firstHalf],
    show firstHalf 1 = lastHalf 0 by apply Subtype.ext; norm_num [firstHalf,lastHalf]] at l
  rw [show lastHalf 1 = 1 by apply Subtype.ext; norm_num [lastHalf]] at r
  exact Transit.unique (p.trans q).continuous (D.reads _) (l.join r)

theorem read_symm (p : Path x y) :
    D.T p.symm = (D.T p)⁻¹ := by
  have e := D.hom (Path.Homotopy.reflSymmTrans p)
  rw [D.read_trans,D.read_refl] at e
  exact eq_inv_of_mul_eq_one_left e.symm

def descend (o : X) : Path.Homotopic.Quotient o o → G :=
  Quotient.lift (fun p : Path o o => (D.T p)⁻¹) (by
    rintro p q ⟨h⟩
    exact congrArg Inv.inv (D.hom h))

def holonomy (o : X) : FundamentalGroup X o →* G where
  toFun g := D.descend o g.asHom
  map_one' := by
    change (D.T (Path.refl o))⁻¹ = 1
    rw [D.read_refl,inv_one]
  map_mul' g h := by
    obtain ⟨p,rfl⟩ := PathClasses.onto g
    obtain ⟨q,rfl⟩ := PathClasses.onto h
    change (D.T (q.trans p))⁻¹ = (D.T p)⁻¹ * (D.T q)⁻¹
    rw [D.read_trans,mul_inv_rev]

theorem holonomy_loop (p : Path x x) :
    D.holonomy x (PathClasses.loop p) = (D.T p)⁻¹ := rfl

end Charts
end LeanK6.PeriodMaps.Atlas
