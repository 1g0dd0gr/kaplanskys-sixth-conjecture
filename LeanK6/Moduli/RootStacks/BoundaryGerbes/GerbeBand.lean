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

public import LeanK6.Moduli.RootStacks.BoundaryGerbes.GerbeKernel

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 85000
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

variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)] (J : Join t s n a)
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)
variable {X X' : On t r S} {Y Y' : On s r S}
local notation "F" => rule J r
local notation "P" => project J r S

open Sew.Band

variable {p : X ⟶ X} {q : Y ⟶ Y}

theorem trivial_characters (e : (P).map (p ×ₘ q) = 𝟙 _) (k : Moduli.Index n) :
    (Sew.line J k).role.eval (Ratios.Line.inertia p) (Ratios.Line.inertia q) = 1 := by
  rw [← projected_character J p q,e,Ratios.Line.inertia_id]

theorem kernel_exact (e : (P).map (p ×ₘ q) = 𝟙 _) :
    action J X Y (Ratios.Line.inertia p (left J)) = p ×ₘ q := by
  apply Prod.ext
  · apply Ratios.Line.inertia_ext
    intro i
    change Ratios.Line.inertia (rotation (some ⟨a,J.mark⟩) _ X) i = Ratios.Line.inertia p i
    rw [inertia_rotation]
    by_cases d : i = left J
    · subst i
      exact ite_eq_left rfl
    have g := trivial_characters J e (leftSlot J i)
    rw [left_role J i d,Sew.Role.eval] at g
    exact (ite_eq_right d).trans g.symm
  · apply Ratios.Line.inertia_ext
    intro j
    change Ratios.Line.inertia (rotation none _ Y) j = Ratios.Line.inertia q j
    rw [inertia_rotation]
    by_cases d : j = right s
    · have g := trivial_characters J e (node J)
      rw [node_role,Sew.Role.eval] at g
      subst j
      exact (ite_eq_left rfl).trans (inv_eq_of_mul_eq_one_right g)
    have g := trivial_characters J e (rightSlot J j)
    rw [right_role J j d,Sew.Role.eval] at g
    exact (ite_eq_right d).trans g.symm

def inertia (X : On t r S) (Y : On s r S) :=
  {u : (X,Y) ⟶ (X,Y) // (P).map u = 𝟙 _}

def band (X : On t r S) (Y : On s r S) : rootsOfUnity r S.unop ≃ inertia J X Y where
  toFun z := ⟨action J X Y z,project_action J X Y z⟩
  invFun p := Ratios.Line.inertia p.val.1 (left J)
  left_inv z := action_faithful J X Y (kernel_exact J (p:=(action J X Y z).1)
    (q:=(action J X Y z).2) (project_action J X Y z))
  right_inv p := Subtype.ext (kernel_exact J (p:=p.val.1) (q:=p.val.2) p.property)


theorem exact_iff (u : (X,Y) ⟶ (X,Y)) :
    (P).map u = 𝟙 _ ↔ ∃ z, action J X Y z = u :=
  ⟨fun h => ⟨(band J X Y).symm ⟨u,h⟩,congrArg Subtype.val
    ((band J X Y).apply_symm_apply ⟨u,h⟩)⟩,by rintro ⟨z,rfl⟩; exact project_action J X Y z⟩

theorem torsor (u v : (X,Y) ⟶ (X',Y')) (e : (P).map u = (P).map v) :
    ∃! z, action J X Y z ≫ u = v := by
  obtain ⟨z,h⟩ := (exact_iff J (v ≫ inv u)).mp (by
    rw [Functor.map_comp,Functor.map_inv,← e,IsIso.hom_inv_id])
  have w : action J X Y z ≫ u = v := by rw [h,Category.assoc,IsIso.inv_hom_id,Category.comp_id]
  exact ⟨z,w,fun _ t => action_faithful J X Y ((cancel_mono u).mp (t.trans w.symm))⟩

abbrev restrictPair (f : T ⟶ S) :=
  (Section.pull (roots t r) f).prod (Section.pull (roots s r) f)

theorem project_res (f : T ⟶ S) :
    (P) ⋙ Section.pull (roots n r) f = restrictPair (t:=t) (s:=s) (r:=r) f ⋙ project J r T := rfl

omit [Fact (2 ≤ n)] in
theorem action_res (X : On t r S) (Y : On s r S) (z : rootsOfUnity r S.unop) (f : T ⟶ S) :
    (restrictPair f).map (action J X Y z) =
      action J (X.restrict f) (Y.restrict f) (rootMap f z) := by
  have h : rootMap f z⁻¹ = (rootMap f z)⁻¹ :=
    Subtype.ext (map_inv (Units.map f.unop.hom.toMonoidHom) z.val)
  exact Prod.ext (rotation_res _ _ _ _)
    ((rotation_res _ _ _ _).trans (congrArg (fun w => rotation none w (Y.restrict f)) h))


end Gerbe

end LeanK6.Divisibility.RootComparison.Etale
end
