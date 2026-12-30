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

public import LeanK6.Moduli.Relabeling.LiftFunctor

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 68000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open LeanK6.Divisibility Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open scoped Classical

variable {S T U V : Site}

open Clutching.Framed
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

namespace Action
variable (F : Action m r)

variable {x y : Local m r S} {x' y' : Local m r T} {x'' y'' : Local m r U}

def step (f : T ⟶ S) (a : x.pull f ⟶ x') :
    ((F.atLocal S).obj x).pull f ⟶ (F.atLocal T).obj x' :=
  eqToHom (F.atLocal_pull f x) ≫ (F.atLocal T).map a

def base (f : T ⟶ S) (b : y.pull f ⟶ y') :
    (frame y).pull f ⟶ frame y' :=
  reset y f ≫ frameHom _ _ b

theorem step_id (x : Local m r S) : F.step (x:=x) (𝟙 S) (𝟙 x) = 𝟙 _ :=
  F.rule.via_id x x

theorem base_id (x : Local m r S) : base (y:=x) (𝟙 S) (𝟙 x) = 𝟙 _ := by
  exact Category.id_comp (𝟙 (frame x))

theorem step_comp (f : T ⟶ S) (g : U ⟶ T) (a : x.pull f ⟶ x') (c : x'.pull g ⟶ x'') :
    res g (F.step (x:=x) f a) ≫ F.step (x:=x') g c =
      F.step (x:=x) (x':=x'') (g ≫ f) (show (x.pull f).pull g ⟶ x'' from (roots m r).map g a ≫ c) :=
  F.rule.via_comp (x:=x) (y:=x) (u:=x') (v:=x') f g a a c c

theorem base_comp (f : T ⟶ S) (g : U ⟶ T) (a : x.pull f ⟶ x') (c : x'.pull g ⟶ x'') :
    res g (base (y:=x) f a) ≫ base (y:=x') g c =
      base (y:=x) (y':=x'') (g ≫ f) (show (x.pull f).pull g ⟶ x'' from (roots m r).map g a ≫ c) := by
  rw [base,base,base,res_comp,Category.assoc,← Category.assoc (res g (frameHom _ _ a)),
    reset_natural,← Category.assoc,← Category.assoc,reset_chain,Category.assoc]
  rfl

abbrev Link (x y : Local m r S) := (F.atLocal S).obj x ⟶ frame y

def Square (u : F.Link x y) (v : F.Link x' y') (f : T ⟶ S)
    (a : x.pull f ⟶ x') (b : y.pull f ⟶ y') : Prop :=
  F.step (x:=x) f a ≫ v = res f u ≫ base (y:=y) f b

namespace Square
variable {F} {u : F.Link x y} {v : F.Link x' y'} {w : F.Link x'' y''}

theorem self (u : F.Link x y) : F.Square u u (𝟙 S) (𝟙 x) (𝟙 y) := by
  rw [Square,F.step_id,base_id,res_refl,Category.id_comp,Category.comp_id]

theorem comp {f : T ⟶ S} {g : U ⟶ T} {a : x.pull f ⟶ x'} {b : y.pull f ⟶ y'}
    {c : x'.pull g ⟶ x''} {d : y'.pull g ⟶ y''}
    (h : F.Square u v f a b) (k : F.Square v w g c d) :
    F.Square u w (g ≫ f) (show (x.pull f).pull g ⟶ x'' from (roots m r).map g a ≫ c)
      (show (y.pull f).pull g ⟶ y'' from (roots m r).map g b ≫ d) := by
  unfold Square at *
  rw [← step_comp (x:=x) (x':=x') F f g a c,← base_comp (x:=y) (x':=y') f g b d,Category.assoc,k,← Category.assoc,← res_comp,h,
    res_comp,res_chain,Category.assoc]

theorem left {f : T ⟶ S} {a a' : x.pull f ⟶ x'} {b : y.pull f ⟶ y'}
    (h : F.Square u v f a b) (k : F.Square u v f a' b) (e : (F.app T).IsEquivalence) :
    a = a' := by
  have l : F.step (x:=x) f a = F.step (x:=x) f a' :=
    (cancel_mono v).mp (Eq.trans h (Eq.symm k))
  exact (frameHom (x.pull f) x').injective ((F.app T).map_injective
    ((cancel_epi (eqToHom (F.atLocal_pull f x))).mp l))

theorem right {f : T ⟶ S} {a : x.pull f ⟶ x'} {b b' : y.pull f ⟶ y'}
    (h : F.Square u v f a b) (k : F.Square u v f a b') : b = b' := by
  have l : base (y:=y) f b = base (y:=y) f b' :=
    (cancel_epi (res f u)).mp (Eq.trans (Eq.symm h) k)
  exact (frameHom (y.pull f) y').injective ((cancel_epi (reset y f)).mp l)

end Square
end Action

end LeanK6.Divisibility.RootAlgebra.LabelAction
end

