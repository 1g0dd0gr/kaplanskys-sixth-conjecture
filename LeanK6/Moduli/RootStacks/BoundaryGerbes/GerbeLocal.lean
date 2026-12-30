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

public import LeanK6.Moduli.RootStacks.BoundaryGerbes.GerbeBand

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

section
variable {A : Atlas} [A.Prestack] {X Y : Section A S}
    (f : T ⟶ S) (h : X.domain f) (k : Y.domain f)
    (a : X.obj f h ⟶ Y.obj f k)

def extend : X.restrict f ⟶ Y.restrict f :=
  inv (X.localMap f h) ≫ Section.basicMap a ≫ Y.localMap f k

theorem extend_app : (extend f h k a).app (𝟙 T) h k = a := by
  rw [extend,Section.app_comp (inv (X.localMap f h)) (Section.basicMap a ≫ Y.localMap f k)
    (𝟙 T) h (Sieve.top_apply _) k,
    Section.app_comp (Section.basicMap a) (Y.localMap f k) (𝟙 T)
      (Sieve.top_apply _) (Sieve.top_apply _) k,Section.app_inv]
  change inv (X.change f h (𝟙 T)) ≫ A.map (𝟙 T) a ≫ Y.change f k (𝟙 T) = a
  rw [X.self,Y.self,A.unit,IsIso.inv_id]
  exact (Category.id_comp (a ≫ 𝟙 _)).trans (Category.comp_id a)

theorem arrow_ext {p q : X.restrict f ⟶ Y.restrict f}
    (e : p.app (𝟙 T) h k = q.app (𝟙 T) h k) : p = q := by
  refine Section.Hom.ext (fun g _ _ => ?_)
  have w := p.natural (𝟙 T) h k g
  rw [e,q.natural] at w
  exact (cancel_epi _).mp w.symm

end

variable {b c : Framed m r S} {b' c' : Framed m r T}
    (x : Normal b) (y : Normal c) (x' : Normal b') (y' : Normal c')

theorem unchange (f : T ⟶ S) (a : b.pull f ⟶ b') (d : c.pull f ⟶ c')
    (u : x.obj ⟶ y.obj) (v : x'.obj ⟶ y'.obj)
    (e : (roots m r).map f u ≫ y.transition y' f d =
      x.transition x' f a ≫ v) :
    res f (unwrap x y u) ≫ d = a ≫ unwrap x' y' v := by
  have w := congrArg (frameHom _ _) e
  rw [frameHom_comp,frameHom_comp,Normal.frame_res,Normal.transition_frame,
    Normal.transition_frame] at w
  simp only [Category.assoc,IsIso.hom_inv_id_assoc] at w
  have z := (cancel_epi (inv (reset x.obj f))).mp w
  apply (cancel_epi (res f x.iso)).mp
  apply (cancel_mono (inv y'.iso)).mp
  simp only [unwrap,res_comp,res_inv,Category.assoc,IsIso.hom_inv_id_assoc,
    IsIso.hom_inv_id,Category.comp_id]
  exact z

variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)] (J : Join t s n a)
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)
variable {X X' : On t r S} {Y Y' : On s r S}
local notation "F" => rule J r
local notation "P" => project J r S


theorem unmap_natural (u : (P).obj (X,Y) ⟶ (P).obj (X',Y')) (f : T ⟶ S)
    (h : (F).domain X Y f) (h' : (F).domain X' Y' f) (g : U ⟶ T) :
    res g (unmap J u f h h') ≫
        (F).change X' Y' f ((F).left _ _ f h') ((F).right _ _ f h') g =
      (F).change X Y f ((F).left _ _ f h) ((F).right _ _ f h) g ≫
        unmap J u (g ≫ f) (((F).domain X Y).downward_closed h g)
          (((F).domain X' Y').downward_closed h' g) :=
  unchange ((F).selected X Y f h) ((F).selected X' Y' f h')
    ((F).selected X Y (g ≫ f) (((F).domain X Y).downward_closed h g))
    ((F).selected X' Y' (g ≫ f) (((F).domain X' Y').downward_closed h' g))
    g _ _ _ _ (u.natural f h h' g)


def lifts (u : (P).obj (X,Y) ⟶ (P).obj (X',Y')) : Sieve S where
  arrows := fun {_T} f => ∃ p : X.restrict f ⟶ X'.restrict f, ∃ q : Y.restrict f ⟶ Y'.restrict f,
    (project J r _T).map (p ×ₘ q) = u.restrict f
  downward_closed := by
    rintro T U f ⟨p,q,e⟩ g
    exact ⟨p.restrict g,q.restrict g,congrArg (fun a => Section.Hom.restrict a g) e⟩

theorem lifts_of_chart (u : (P).obj (X,Y) ⟶ (P).obj (X',Y')) (f : T ⟶ S)
    (h : (F).domain X Y f) (h' : (F).domain X' Y' f)
    (p : X.obj f ((F).left X Y f h) ⟶ X'.obj f ((F).left X' Y' f h'))
    (q : Y.obj f ((F).right X Y f h) ⟶ Y'.obj f ((F).right X' Y' f h'))
    (e : assembleMap J p q = unmap J u f h h') : lifts J u f := by
  let a := extend f ((F).left _ _ f h) ((F).left _ _ f h') p
  let b := extend f ((F).right _ _ f h) ((F).right _ _ f h') q
  refine ⟨a,b,arrow_ext (X:=(P).obj (X,Y)) (Y:=(P).obj (X',Y')) f h h' ?_⟩
  apply unwrap_injective ((F).selected X Y f h) ((F).selected X' Y' f h')
  refine (unmap_map J a b (𝟙 T) h h').trans ?_
  exact (congrArg₂ (assembleMap J) (extend_app f _ _ p) (extend_app f _ _ q)).trans e

end Gerbe

end LeanK6.Divisibility.RootComparison.Etale
end
