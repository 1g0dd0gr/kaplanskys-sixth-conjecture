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

public import LeanK6.Moduli.Stacks.Orbifolds.Descent
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps

namespace LeanK6.Divisibility.Orbifold

universe u v w z

open scoped unitInterval

namespace Atlas

variable {A B : Atlas}

def Map.onArrow (F : Map A B) (g : Arrow A.Obj) : Arrow B.Obj :=
  ⟨F.base.obj g.src,F.base.obj g.tgt,F.base.map g.hom⟩

structure Refinement (A B : Atlas) where
  proj : Map A B
  onto : Function.Surjective proj.base.obj
  covering : IsCoveringMap proj.base.obj
  [full : proj.base.Full]
  [faithful : proj.base.Faithful]
  continuous_family : ∀ g : I → Arrow A.Obj, Continuous (fun t => (g t).src) →
    Continuous (fun t => (g t).tgt) → Continuous (fun t => proj.onArrow (g t)) → Continuous g

attribute [instance] Refinement.full Refinement.faithful

namespace Refinement

variable (R : Refinement A B)

abbrev Fiber (x : B.Obj) := R.proj.base.obj ⁻¹' {x}

def choose (x : B.Obj) : R.Fiber x := ⟨(R.onto x).choose,(R.onto x).choose_spec⟩

def over (x : A.Obj) : R.Fiber (R.proj.base.obj x) := ⟨x,rfl⟩

variable {x y z : B.Obj}

theorem above (a : R.Fiber x) : R.proj.base.obj a.val = x := a.property

def liftArrow (g : x ⟶ y) (a : R.Fiber x) (b : R.Fiber y) : a.val ⟶ b.val :=
  R.proj.base.preimage (eqToHom (R.above a) ≫ g ≫ eqToHom (R.above b).symm)

theorem liftArrow_proj (g : x ⟶ y) (a : R.Fiber x) (b : R.Fiber y) :
    R.proj.base.map (R.liftArrow g a b) =
      eqToHom (R.above a) ≫ g ≫ eqToHom (R.above b).symm :=
  R.proj.base.map_preimage _

theorem liftArrow_id (a : R.Fiber x) : R.liftArrow (𝟙 x) a a = 𝟙 a.val := by
  apply R.proj.base.map_injective
  rw [R.liftArrow_proj,R.proj.base.map_id,Category.id_comp,eqToHom_trans,eqToHom_refl]

theorem liftArrow_comp (g : x ⟶ y) (h : y ⟶ z) (a : R.Fiber x) (b : R.Fiber y) (c : R.Fiber z) :
    R.liftArrow g a b ≫ R.liftArrow h b c = R.liftArrow (g ≫ h) a c := by
  apply R.proj.base.map_injective
  simp only [R.proj.base.map_comp,R.liftArrow_proj,Category.assoc,eqToHom_trans_assoc,
    eqToHom_refl,Category.id_comp]

theorem liftArrow_image {u v : A.Obj} (g : u ⟶ v) :
    R.liftArrow (R.proj.base.map g) (R.over u) (R.over v) = g := by
  apply R.proj.base.map_injective
  rw [R.liftArrow_proj]
  change 𝟙 _ ≫ R.proj.base.map g ≫ 𝟙 _ = R.proj.base.map g
  rw [Category.comp_id,Category.id_comp]

def shift (g : x ⟶ y) (a : R.Fiber x) (b : R.Fiber y) : A.vertex a.val ⟶ A.vertex b.val :=
  A.jump (R.liftArrow g a b)

theorem shift_id (a : R.Fiber x) : R.shift (𝟙 x) a a = 𝟙 (A.vertex a.val) := by
  rw [shift,R.liftArrow_id,A.jump_id]

theorem shift_comp (g : x ⟶ y) (h : y ⟶ z) (a : R.Fiber x) (b : R.Fiber y) (c : R.Fiber z) :
    R.shift g a b ≫ R.shift h b c = R.shift (g ≫ h) a c := by
  rw [shift,shift,← A.jump_comp,R.liftArrow_comp]
  rfl

theorem shift_image {u v : A.Obj} (g : u ⟶ v) :
    R.shift (R.proj.base.map g) (R.over u) (R.over v) = A.jump g := by
  rw [shift,R.liftArrow_image]

def liftTransition (g : Arrow B.Obj) (a : R.Fiber g.src) (b : R.Fiber g.tgt) : Arrow A.Obj :=
  ⟨a.val,b.val,R.liftArrow g.hom a b⟩

theorem transition_proj (g : Arrow B.Obj) (a : R.Fiber g.src) (b : R.Fiber g.tgt) :
    R.proj.onArrow (R.liftTransition g a b) = g := by
  cases g with
  | mk x y g =>
    change (⟨R.proj.base.obj a.val,R.proj.base.obj b.val,
      R.proj.base.map (R.liftArrow g a b)⟩ : Arrow B.Obj) = ⟨x,y,g⟩
    rw [R.liftArrow_proj]
    have e {x' y' : B.Obj} (hx : x' = x) (hy : y' = y) :
        (⟨x',y',eqToHom hx ≫ g ≫ eqToHom hy.symm⟩ : Arrow B.Obj) = ⟨x,y,g⟩ := by
      subst x' y'
      simp
    exact e (R.above a) (R.above b)

theorem arrow_injective {g h : Arrow A.Obj} (s : g.src = h.src) (t : g.tgt = h.tgt)
    (e : R.proj.onArrow g = R.proj.onArrow h) : g = h := by
  cases g
  cases h
  dsimp only [Map.onArrow] at *
  subst_vars
  simp only [Arrow.mk.injEq,heq_eq_eq,true_and] at e ⊢
  exact R.proj.base.map_injective e

theorem injective_segment {u v : A.Obj} {p q : Path.Homotopic.Quotient u v}
    (h : p.map R.proj.onPoints = q.map R.proj.onPoints) : p = q := by
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨q,rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  rw [← Path.Homotopic.Quotient.mk_map,← Path.Homotopic.Quotient.mk_map,
    Path.Homotopic.Quotient.eq] at h
  apply _root_.Quotient.sound
  refine (R.covering.homotopicRel_iff_comp (f₀ := p.toContinuousMap)
    (f₁ := q.toContinuousMap) (S := {0,1}) ⟨0,.inl rfl,p.source.trans q.source.symm⟩).mpr ?_
  exact h

end Refinement

end Atlas

end LeanK6.Divisibility.Orbifold
end
