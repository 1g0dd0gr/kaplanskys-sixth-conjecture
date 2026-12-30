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

public import LeanK6.Moduli.Stacks.Orbifolds.PathLifts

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

namespace Atlas.Refinement

variable {A B : Atlas} (R : Refinement A B) {x y z : B.Obj}

def backwardData : Descent B A.Orb where
  obj x := A.vertex (R.choose x).val
  segment p := R.step p (R.choose _) (R.choose _)
  jump g := R.shift g (R.choose _) (R.choose _)
  segment_refl _ := (R.step_refl _ _).trans (R.shift_id _)
  segment_trans p q := R.step_trans p q _ _ _
  jump_id _ := R.shift_id _
  jump_comp g h := (R.shift_comp g h _ _ _).symm
  square p := R.step_square p _ _ _ _

def inverse : B.Orb ⥤ A.Orb := R.backwardData.functor

theorem inverse_segment (p : Path.Homotopic.Quotient x y) :
    R.inverse.map (B.segment p) = R.step p (R.choose x) (R.choose y) :=
  R.backwardData.map_segment p

theorem inverse_jump (g : x ⟶ y) :
    R.inverse.map (B.jump g) = R.shift g (R.choose x) (R.choose y) :=
  R.backwardData.map_jump g

def up (p : A.Orb) : p ⟶ R.inverse.obj (R.proj.induced.obj p) :=
  R.shift (𝟙 _) (R.over (A.point p)) (R.choose _)

theorem up_segment {u v : A.Obj} (p : Path.Homotopic.Quotient u v) :
    A.segment p ≫ R.up (A.vertex v) =
      R.up (A.vertex u) ≫ R.inverse.map (R.proj.induced.map (A.segment p)) := by
  rw [R.proj.map_segment,R.inverse_segment]
  change A.segment p ≫ R.shift (𝟙 _) (R.over v) (R.choose _) =
    R.shift (𝟙 _) (R.over u) (R.choose _) ≫ R.step _ _ _
  rw [R.step_base,R.step_image]

theorem up_jump {u v : A.Obj} (g : u ⟶ v) :
    A.jump g ≫ R.up (A.vertex v) =
      R.up (A.vertex u) ≫ R.inverse.map (R.proj.induced.map (A.jump g)) := by
  rw [R.proj.map_jump,R.inverse_jump]
  change A.jump g ≫ R.shift (𝟙 _) (R.over v) (R.choose _) =
    R.shift (𝟙 _) (R.over u) (R.choose _) ≫ R.shift _ _ _
  rw [← R.shift_image g,R.shift_comp,R.shift_comp,Category.comp_id,Category.id_comp]

def unitIso : 𝟭 A.Orb ≅ R.proj.induced ⋙ R.inverse :=
  NatIso.ofComponents (fun x => asIso (R.up x))
    (fun f => Atlas.naturality (F := 𝟭 A.Orb) (G := R.proj.induced ⋙ R.inverse)
      R.up R.up_segment R.up_jump f)

theorem segment_cast (B : Atlas) {x y x' y' : B.Obj} (p : Path.Homotopic.Quotient x y)
    (hx : x' = x) (hy : y' = y) :
    B.segment (p.cast hx hy) =
      B.jump (eqToHom hx) ≫ B.segment p ≫ B.jump (eqToHom hy.symm) := by
  subst x' y'
  simp [B.jump_id]

theorem down_shift (g : x ⟶ y) (a : R.Fiber x) (b : R.Fiber y) :
    R.proj.induced.map (R.shift g a b) ≫ B.jump (eqToHom (R.above b)) =
      B.jump (eqToHom (R.above a)) ≫ B.jump g := by
  rw [shift,R.proj.map_jump,R.liftArrow_proj,← B.jump_comp,← B.jump_comp]
  simp only [Category.assoc,eqToHom_trans,eqToHom_refl,Category.comp_id]

theorem down_step (p : Path.Homotopic.Quotient x y) (a : R.Fiber x) (b : R.Fiber y) :
    R.proj.induced.map (R.step p a b) ≫ B.jump (eqToHom (R.above b)) =
      B.jump (eqToHom (R.above a)) ≫ B.segment p := by
  have h : (R.covering.liftPathQuotient p a).map R.proj.onPoints =
      p.cast (R.above a) (R.above (R.last p a)) :=
    R.covering.map_liftPathQuotient p a
  rw [step,R.proj.induced.map_comp,Category.assoc,R.down_shift,B.jump_id,Category.comp_id,
    rise,R.proj.map_segment,h,segment_cast,Category.assoc,Category.assoc,
    ← B.jump_comp,eqToHom_trans,eqToHom_refl,B.jump_id,Category.comp_id]

def down (q : B.Orb) : R.proj.induced.obj (R.inverse.obj q) ⟶ q :=
  B.jump (eqToHom (R.above (R.choose (B.point q))))

theorem down_segment (p : Path.Homotopic.Quotient x y) :
    R.proj.induced.map (R.inverse.map (B.segment p)) ≫ R.down (B.vertex y) =
      R.down (B.vertex x) ≫ B.segment p := by
  rw [R.inverse_segment]
  exact R.down_step p (R.choose x) (R.choose y)

theorem down_jump (g : x ⟶ y) :
    R.proj.induced.map (R.inverse.map (B.jump g)) ≫ R.down (B.vertex y) =
      R.down (B.vertex x) ≫ B.jump g := by
  rw [R.inverse_jump]
  exact R.down_shift g (R.choose x) (R.choose y)

def counitIso : R.inverse ⋙ R.proj.induced ≅ 𝟭 B.Orb :=
  NatIso.ofComponents (fun x => asIso (R.down x))
    (fun f => Atlas.naturality (F := R.inverse ⋙ R.proj.induced) (G := 𝟭 B.Orb)
      R.down R.down_segment R.down_jump f)

def equivalence : A.Orb ≌ B.Orb where
  functor := R.proj.induced
  inverse := R.inverse
  unitIso := R.unitIso
  counitIso := R.counitIso
  functor_unitIso_comp p := by
    let x := A.point p
    change R.proj.induced.map (R.shift (𝟙 _) (R.over x) (R.choose _)) ≫
      B.jump (eqToHom (R.above (R.choose _))) = 𝟙 _
    rw [R.down_shift,B.jump_id,Category.comp_id]
    exact B.jump_id _

theorem projection_equivalence : R.proj.induced.IsEquivalence :=
  inferInstanceAs R.equivalence.functor.IsEquivalence

def homEquiv (p q : A.Orb) : (p ⟶ q) ≃ (R.proj.induced.obj p ⟶ R.proj.induced.obj q) :=
  R.equivalence.fullyFaithfulFunctor.homEquiv

theorem homEquiv_apply {p q : A.Orb} (u : p ⟶ q) :
    R.homEquiv p q u = R.proj.induced.map u := rfl

end Atlas.Refinement

end LeanK6.Divisibility.Orbifold
end
