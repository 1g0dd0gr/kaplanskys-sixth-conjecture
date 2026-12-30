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

public import LeanK6.Moduli.RootStacks.BoundaryGerbes.GerbeLocal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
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

def rebase {x x' : Local m r S} (f : T ⟶ S)
    (p : (frame x).pull f ⟶ (frame x').pull f) : x.pull f ⟶ x'.pull f :=
  (frameHom _ _).symm (inv (reset x f) ≫ p ≫ reset x' f)

theorem rebase_scale {x x' : Local m r S} (f : T ⟶ S)
    (p : (frame x).pull f ⟶ (frame x').pull f) :
    scale (frameHom _ _ (rebase f p)) = scale p := by
  funext k
  rw [rebase,Equiv.apply_symm_apply]
  simp only [reset,inv_eqToHom,scale_comp,scale_eqToHom,mul_one,one_mul]


omit [NeZero r] in
theorem transport_lift {A B : Atlas} (L : Rule A B m r) (f : T ⟶ S)
    {x x' : A.Obj S} {y y' : B.Obj S} {z z' : A.Obj T} {w w' : B.Obj T}
    (u : L.obj x y ⟶ L.obj x' y') (v : L.obj z w ⟶ L.obj z' w')
    (a : x.pull f ⟶ z) (b : y.pull f ⟶ w) (a' : x'.pull f ⟶ z') (b' : y'.pull f ⟶ w')
    (p : x.pull f ⟶ x'.pull f) (q : y.pull f ⟶ y'.pull f)
    (e : res f u ≫ L.via f a' b' = L.via f a b ≫ v)
    (d : res f u ≫ eqToHom (L.pull f x' y') = eqToHom (L.pull f x y) ≫ L.map p q) :
    L.map (inv a ≫ p ≫ a') (inv b ≫ q ≫ b') = v := by
  rw [Rule.via,Rule.via,← Category.assoc,d,Category.assoc,Category.assoc,
    cancel_epi,← L.map_comp] at e
  apply (cancel_epi (L.map a b)).mp
  rw [← L.map_comp,IsIso.hom_inv_id_assoc,IsIso.hom_inv_id_assoc]
  exact e

variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)] (J : Join t s n a)
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)

variable {x x' : Local t r S} {y y' : Local s r S}
    (u : assemble J x y ⟶ assemble J x' y')

theorem rebase_raw (f : T ⟶ S) (h : Sew.Band.sieve J u f) :
    ∃ p : x.pull f ⟶ x'.pull f, ∃ q : y.pull f ⟶ y'.pull f,
      res f u ≫ eqToHom (assemble_pull J f x' y') =
        eqToHom (assemble_pull J f x y) ≫ assembleMap J p q := by
  obtain ⟨z⟩ := h
  let p : (frame x).pull f ⟶ (frame x').pull f := z.val.1
  let q : (frame y).pull f ⟶ (frame y').pull f := z.val.2
  refine ⟨rebase f p,rebase f q,hom_ext fun k => ?_⟩
  rw [scale_comp,scale_comp,scale_eqToHom,scale_eqToHom,mul_one,one_mul]
  change Units.map f.unop.hom.toMonoidHom (scale u k) =
    (Sew.line J k).role.eval (scale (frameHom _ _ (rebase f p)))
      (scale (frameHom _ _ (rebase f q)))
  rw [rebase_scale,rebase_scale]
  exact (Sew.Band.pull_scale J u f.unop.hom k).symm.trans
    (congrArg (fun v => v.scale k) z.property.symm)

variable {X X' : On t r S} {Y Y' : On s r S}
local notation "F" => rule J r
local notation "P" => project J r S


theorem locally_full (v : (P).obj (X,Y) ⟶ (P).obj (X',Y')) :
    lifts J v ∈ etaleTopology S := by
  apply etaleTopology.transitive (etaleTopology.intersection_covering
    ((F).covers X Y) ((F).covers X' Y'))
  rintro T f ⟨h,h'⟩
  let w := unmap J v f h h'
  refine etaleTopology.superset_covering ?_ (Sew.Band.covering J (Z:=T) w)
  intro U g hg
  obtain ⟨p,q,d⟩ := rebase_raw J w g hg
  exact lifts_of_chart J v (g ≫ f) (((F).domain X Y).downward_closed h g)
    (((F).domain X' Y').downward_closed h' g) _ _
    (transport_lift (F) g w _
    (X.change f ((F).left _ _ f h) g) (Y.change f ((F).right _ _ f h) g)
    (X'.change f ((F).left _ _ f h') g) (Y'.change f ((F).right _ _ f h') g)
    p q (unmap_natural J v f h h' g) d)

open SiteCover

theorem complex_onto (x y : On t r complexPoint × On s r complexPoint) :
    Function.Surjective (fun u : x ⟶ y => (project J r complexPoint).map u) := by
  rintro u
  obtain ⟨p,q,e⟩ := (show lifts J (X:=x.1) (Y:=x.2) (X':=y.1) (Y':=y.2) u (𝟙 complexPoint)
    from etale_le_pointTopology _ (locally_full J u) _)
  exact ⟨p ×ₘ q,e⟩

end Gerbe

end LeanK6.Divisibility.RootComparison.Etale
end
