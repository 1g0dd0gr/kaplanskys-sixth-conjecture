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

public import LeanK6.TensorNorms.TensorTrees.Cups
public import LeanK6.TensorNorms.TensorTrees.Caps
public import LeanK6.TensorNorms.TensorTrees.Bridge

/-! # The four duality maps in tree coordinates -/
@[expose] public section
noncomputable section
namespace LeanK6.Tree
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Module Matrix
open LeanK6.Simple LeanK6.Exhaust LeanK6.Structure LeanK6.Rigidity LeanK6.Ultra LeanK6.Tower
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra copies Copies.product Copies.singleton Copies.family Copies.flip Copies.together
set_option maxHeartbeats 180000
set_option maxRecDepth 4500

variable {p : ℕ} [Fact p.Prime] {S H J ι : Type}
    [Ring H] [HopfAlgebra (PadicAlgCl p) H] [Ring J] [HopfAlgebra (Local p) J]
    [Fintype ι] [DecidableEq ι] {t : Table ι} [Fintype S] [DecidableEq S]
    {b : Basis ι (PadicAlgCl p) H} {c : Basis ι (Local p) J}
    (hb : Fits b t) (hc : Fits c t)
    (hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H)))
    (hs' : Function.Involutive (HopfAlgebra.antipode (Local p) (A := J)))
    (L : S → Letter.{0} t (read b)) (L' : S → Letter.{0} t (read c))
    (D : Shape S) (F : Rules S)
local notation "k" => PadicAlgCl p
local notation "K" => Local p

namespace Bridge
variable {hb hc hs hs' L L' D F} (R : Bridge hb hc hs hs' L L' D F)
local notation "X" => W.obj hs L hb
local notation "Y" => W.obj hs' L' hc


theorem _root_.LeanK6.Tree.Setup.different {E H ι S : Type} [Field E] [Ring H]
    [HopfAlgebra E H] [Fintype ι] [DecidableEq ι] {t : Table ι} [Fintype S] [DecidableEq S]
    {b : Basis ι E H} {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode E (A := H))}
    {L : S → Letter.{0} t (read b)} {D : Shape S} {F : Rules S} (P : Setup hb hs L D F)
    (u : W S) (a c : S) (i : (copies D F u).I a) (j : (copies D F u).I c) (he : a ≠ c) :
    (P.atWord u).p c j * (P.atWord u).u a i = 0 :=
  P.family.off a c he _ (Maps.comp ((P.atWord u).hp c j) ((P.atWord u).hu a i))

theorem _root_.LeanK6.Tree.Setup.unequal {E H ι S : Type} [Field E] [Ring H]
    [HopfAlgebra E H] [Fintype ι] [DecidableEq ι] {t : Table ι} [Fintype S] [DecidableEq S]
    {b : Basis ι E H} {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode E (A := H))}
    {L : S → Letter.{0} t (read b)} {D : Shape S} {F : Rules S} (P : Setup hb hs L D F)
    (u : W S) (a : S) (i j : (copies D F u).I a) (he : i ≠ j) :
    (P.atWord u).p a i * (P.atWord u).u a j = 0 := by
  rw [(P.atWord u).dual, if_neg he]

theorem cup (u : W S) :
    R.Rel .unit (u.dual.tensor u)
      (fun _ => Duality.cup k (X u).V) (Duality.cup K (Y u).V) := by
  refine ⟨fun n => (R.stage n).legal (.cup (.atom (X u))),
    R.limit.legal (.cup (.atom (Y u))),?_⟩
  rintro d ⟨a,c₀,i,j,r⟩ ⟨rfl⟩
  by_cases he : c₀ = D.dual a
  · subst c₀
    by_cases hm : i = j
    · subst j
      exact Block.of_eq (R.converges ⟨.marked (.cup a) false,LeanK6.Structure.single F.n (a,D.dual a,D.unit) r,Shape.emptyIndex F⟩)
        (fun n => (R.finite n).cup_on u a i r) (R.infinite.cup_on u a i r)
    · exact Block.zero (fun n => (R.stage n).cup_off u a (D.dual a) i j r
        ((R.stage n).unequal u (D.dual a) j i (Ne.symm hm))) (
        R.limit.cup_off u a (D.dual a) i j r
        (R.limit.unequal u (D.dual a) j i (Ne.symm hm)))
  · exact Block.zero (fun n => (R.stage n).cup_off u a c₀ i j r
        ((R.stage n).different u (D.dual a) c₀ i j (Ne.symm he))) (
        R.limit.cup_off u a c₀ i j r
        (R.limit.different u (D.dual a) c₀ i j (Ne.symm he)))

theorem cupLeft (u : W S) :
    R.Rel .unit (u.tensor u.dual)
      (fun _ => Duality.cup k (X u).V) (Duality.cup K (Y u).V) := by
  refine ⟨fun n => (R.stage n).legal (.cupLeft (.atom (X u))),
    R.limit.legal (.cupLeft (.atom (Y u))),?_⟩
  rintro d ⟨c₀,a,j,i,r⟩ ⟨rfl⟩
  by_cases he : c₀ = D.dual a
  · subst c₀
    by_cases hm : i = j
    · subst j
      exact Block.of_eq (R.converges ⟨.marked (.opposite a) false,LeanK6.Structure.single F.n (D.dual a,a,D.unit) r,Shape.emptyIndex F⟩)
        (fun n => (R.finite n).cupLeft_on u a i r) (R.infinite.cupLeft_on u a i r)
    · exact Block.zero (fun n => (R.stage n).cupLeft_off u a (D.dual a) i j r
        ((R.stage n).unequal u (D.dual a) j i (Ne.symm hm))) (
        R.limit.cupLeft_off u a (D.dual a) i j r
        (R.limit.unequal u (D.dual a) j i (Ne.symm hm)))
  · exact Block.zero (fun n => (R.stage n).cupLeft_off u a c₀ i j r
        ((R.stage n).different u (D.dual a) c₀ i j (Ne.symm he))) (
        R.limit.cupLeft_off u a c₀ i j r
        (R.limit.different u (D.dual a) c₀ i j (Ne.symm he)))

theorem capLeft (u : W S) :
    R.Rel (u.dual.tensor u) .unit
      (fun _ => Duality.cap k (X u).V) (Duality.cap K (Y u).V) := by
  refine ⟨fun n => (R.stage n).legal (.capLeft (.atom (X u))),
    R.limit.legal (.capLeft (.atom (Y u))),?_⟩
  rintro d ⟨rfl⟩ ⟨a,c₀,i,j,r⟩
  by_cases he : c₀ = D.dual a
  · subst c₀
    by_cases hm : i = j
    · subst j
      exact Block.of_eq (R.converges ⟨.marked (.cup a) true,Shape.emptyIndex F,LeanK6.Structure.single F.n (a,D.dual a,D.unit) r⟩)
        (fun n => (R.finite n).capLeft_on u a i r) (R.infinite.capLeft_on u a i r)
    · exact Block.zero (fun n => (R.stage n).capLeft_off u a (D.dual a) i j r
        ((R.stage n).unequal u (D.dual a) i j hm)) (
        R.limit.capLeft_off u a (D.dual a) i j r
        (R.limit.unequal u (D.dual a) i j hm))
  · exact Block.zero (fun n => (R.stage n).capLeft_off u a c₀ i j r
        ((R.stage n).different u c₀ (D.dual a) j i he)) (
        R.limit.capLeft_off u a c₀ i j r
        (R.limit.different u c₀ (D.dual a) j i he))

theorem cap (u : W S) :
    R.Rel (u.tensor u.dual) .unit
      (fun _ => Duality.cap k (X u).V) (Duality.cap K (Y u).V) := by
  refine ⟨fun n => (R.stage n).legal (.cap (.atom (X u))),
    R.limit.legal (.cap (.atom (Y u))),?_⟩
  rintro d ⟨rfl⟩ ⟨c₀,a,j,i,r⟩
  by_cases he : c₀ = D.dual a
  · subst c₀
    by_cases hm : i = j
    · subst j
      exact Block.of_eq (R.converges ⟨.marked (.opposite a) true,Shape.emptyIndex F,LeanK6.Structure.single F.n (D.dual a,a,D.unit) r⟩)
        (fun n => (R.finite n).cap_on u a i r) (R.infinite.cap_on u a i r)
    · exact Block.zero (fun n => (R.stage n).cap_off u a (D.dual a) i j r
        ((R.stage n).unequal u (D.dual a) i j hm)) (
        R.limit.cap_off u a (D.dual a) i j r
        (R.limit.unequal u (D.dual a) i j hm))
  · exact Block.zero (fun n => (R.stage n).cap_off u a c₀ i j r
        ((R.stage n).different u c₀ (D.dual a) j i he)) (
        R.limit.cap_off u a c₀ i j r
        (R.limit.different u c₀ (D.dual a) j i he))


end Bridge
end LeanK6.Tree
