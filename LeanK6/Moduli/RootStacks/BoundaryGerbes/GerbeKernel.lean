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

public import LeanK6.Moduli.RootStacks.BoundaryGerbes.GerbeTurn

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 75000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical CategoryTheory.Prod
variable {S T U V : Site}
open Algebraic RootAlgebra Clutching
open LeanK6.PeriodMaps.Spheres
namespace Gerbe
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open Framed
variable {b c : Framed m r S}

def unwrap (x : Normal b) (y : Normal c) (u : x.obj ⟶ y.obj) : b ⟶ c :=
  inv x.iso ≫ frameHom x.obj y.obj u ≫ y.iso

theorem unwrap_map (x : Normal b) (y : Normal c) (v : b ⟶ c) :
    unwrap x y (x.map y v) = v := by
  refine (congrArg (fun a => inv x.iso ≫ a ≫ y.iso) (x.transition_frame y (𝟙 S) v)).trans ?_
  rw [res_refl]
  change inv x.iso ≫ (inv (𝟙 (frame x.obj)) ≫ x.iso ≫ v ≫ inv y.iso) ≫ y.iso = v
  simp only [IsIso.inv_id,Category.id_comp,Category.assoc,IsIso.inv_hom_id_assoc,
    IsIso.inv_hom_id,Category.comp_id]

theorem unwrap_scale (x : Normal b) (u : x.obj ⟶ x.obj) (k : Moduli.Index m) :
    Ratios.Line.localScale u k = scale (unwrap x x u) k := by
  have e : x.iso ≫ unwrap x x u = frameHom x.obj x.obj u ≫ x.iso := by
    rw [unwrap,IsIso.hom_inv_id_assoc]
  have t := congrArg (fun v => scale v k) e
  rw [scale_comp,scale_comp,mul_comm] at t
  exact (mul_right_cancel t).symm

theorem unwrap_injective (x : Normal b) (y : Normal c) : Function.Injective (unwrap x y) := by
  intro p q e
  apply (frameHom _ _).injective
  exact (cancel_mono y.iso).mp ((cancel_epi (inv x.iso)).mp e)

variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)] (J : Join t s n a)
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)
abbrev project (r : ℕ) [NeZero r] (S : Site) : On t r S × On s r S ⥤ On n r S :=
  ((Clutching.algebraic J r).app (.mk (op S))).toFunctor

variable {X X' : On t r S} {Y Y' : On s r S}
local notation "F" => rule J r
local notation "P" => project J r S

def unmap (u : (P).obj (X,Y) ⟶ (P).obj (X',Y')) (f : T ⟶ S)
    (h : (F).domain X Y f) (h' : (F).domain X' Y' f) :
    assemble J (X.obj f ((F).left X Y f h)) (Y.obj f ((F).right X Y f h)) ⟶
      assemble J (X'.obj f ((F).left X' Y' f h')) (Y'.obj f ((F).right X' Y' f h')) :=
  unwrap ((F).selected X Y f h) ((F).selected X' Y' f h') (u.app f h h')

theorem unmap_map (p : X ⟶ X') (q : Y ⟶ Y') (f : T ⟶ S)
    (h : (F).domain X Y f) (h' : (F).domain X' Y' f) :
    unmap J ((P).map (p ×ₘ q)) f h h' =
      assembleMap J (p.app f ((F).left X Y f h) ((F).left X' Y' f h'))
        (q.app f ((F).right X Y f h) ((F).right X' Y' f h')) :=
  unwrap_map _ _ _

def action (X : On t r S) (Y : On s r S) (z : rootsOfUnity r S.unop) :
    (X,Y) ⟶ (X,Y) :=
  rotation (some ⟨a,J.mark⟩) z X ×ₘ rotation none z⁻¹ Y

omit [Fact (2 ≤ n)] in
theorem action_mul (X : On t r S) (Y : On s r S) (z w : rootsOfUnity r S.unop) :
    action J X Y (z * w) = action J X Y z ≫ action J X Y w := by
  rw [action,mul_inv,rotation_mul,rotation_mul]
  rfl

omit [Fact (2 ≤ n)] in
theorem action_nat (z : rootsOfUnity r S.unop) (u : (X,Y) ⟶ (X',Y')) :
    action J X Y z ≫ u = u ≫ action J X' Y' z := by
  exact Prod.ext (rotation_nat _ _ u.1) (rotation_nat _ _ u.2)

omit [Fact (2 ≤ n)] in
theorem action_faithful (X : On t r S) (Y : On s r S) :
    Function.Injective (action J X Y) :=
  fun _ _ e => faithful _ X (congrArg Prod.fst e)


open Sew.Band

theorem projected_character (p : X ⟶ X) (q : Y ⟶ Y) (k : Moduli.Index n) :
    Ratios.Line.inertia ((P).map (p ×ₘ q)) k =
      (Sew.line J k).role.eval (Ratios.Line.inertia p) (Ratios.Line.inertia q) := by
  apply Subtype.ext
  apply Ratios.Line.inertia_eq ((F).covers X Y)
  intro T f h
  let φ := (Units.map f.unop.hom.toMonoidHom).comp (rootsOfUnity r S.unop).subtype
  rw [Ratios.Line.inertia_res _ _ _ h]
  refine (unwrap_scale ((F).selected X Y f h) _ k).trans ?_
  refine (congrArg (fun u => scale u k) (unmap_map J p q f h h)).trans ?_
  refine Eq.trans ?_ ((Sew.line J k).role.map φ (Ratios.Line.inertia p)
    (Ratios.Line.inertia q)).symm
  exact congrArg₂ (Sew.line J k).role.eval
    (funext fun i => (Ratios.Line.inertia_res p i f ((F).left X Y f h)).symm)
    (funext fun i => (Ratios.Line.inertia_res q i f ((F).right X Y f h)).symm)

theorem project_action (X : On t r S) (Y : On s r S) (z : rootsOfUnity r S.unop) :
    (P).map (action J X Y z) = 𝟙 _ := by
  apply Ratios.Line.inertia_ext
  intro k
  rw [Ratios.Line.inertia_id,action,projected_character]
  rcases relevant J k with rfl|⟨i,hi,rfl⟩|⟨j,hj,rfl⟩|e
  · rw [node_role,Sew.Role.eval,inertia_rotation,inertia_rotation,left,right,ite_eq_left rfl,
      ite_eq_left rfl,mul_inv_cancel]
  · rw [left_role J i hi,Sew.Role.eval,inertia_rotation]
    exact ite_eq_right hi
  · rw [right_role J j hj,Sew.Role.eval,inertia_rotation]
    exact ite_eq_right hj
  · rw [e,Sew.Role.eval]

end Gerbe

end LeanK6.Divisibility.RootComparison.Etale
end
