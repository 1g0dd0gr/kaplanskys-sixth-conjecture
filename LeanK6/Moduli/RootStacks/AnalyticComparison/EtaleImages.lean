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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleLifts

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

open Algebraic RootAlgebra

namespace Bundled
variable {m r : ℕ}

variable [Fact (2 ≤ m)] [NeZero r] {x y : (Bundle.objects m r).Pt S.unop}

abbrev Shared (x y : (Bundle.objects m r).Pt S.unop) : Sieve S := Domain x ⊓ Domain y

omit [Fact (2 ≤ m)] [NeZero r] in
theorem shared_cover (x y : (Bundle.objects m r).Pt S.unop) :
    Shared (S:=S) x y ∈ etaleTopology S :=
  etaleTopology.intersection_covering (Gather.covering _ _) (Gather.covering _ _)

def localImage (p : lift (S:=S) x ⟶ lift y) (f : T ⟶ S) (h : Shared x y f) :
    (Bundle.arrows m r).Pt T.unop :=
  send (p.app f h.1 h.2)

theorem localImage_res (p : lift (S:=S) x ⟶ lift y) (f : T ⟶ S) (h : Shared x y f)
    (g : U ⟶ T) :
    Affine.push g.unop.hom (localImage p f h) =
      localImage p (g ≫ f) ((Shared x y).downward_closed h g) := by
  rw [localImage,localImage,← send_pull]
  exact (jump_commutes (chart_change x f h.1 g) (chart_change y f h.2 g) _ _).mp
    (p.natural f h.1 h.2 g)

def image (p : lift (S:=S) x ⟶ lift y) : (Bundle.arrows m r).Pt S.unop :=
  (glue_affine (shared_cover x y) (localImage p) (localImage_res p)).choose

theorem image_app (p : lift (S:=S) x ⟶ lift y) (f : T ⟶ S) (h : Shared x y f) :
    Affine.push f.unop.hom (image p) = send (p.app f h.1 h.2) :=
  (glue_affine (shared_cover x y) (localImage p) (localImage_res p)).choose_spec f h

theorem image_source (p : lift (S:=S) x ⟶ lift y) :
    (Bundle.source m r).app (image p) = x := by
  refine unique_affine (shared_cover (S:=S) x y) _ _ ?_
  intro T f h
  rw [Regular.push_app,image_app p f h,start]
  exact chart_eq x f h.1

theorem image_target (p : lift (S:=S) x ⟶ lift y) :
    (Bundle.target m r).app (image p) = y := by
  refine unique_affine (shared_cover (S:=S) x y) _ _ ?_
  intro T f h
  rw [Regular.push_app,image_app p f h,stop]
  exact chart_eq y f h.2

theorem image_injective : Function.Injective (image (S:=S) (x:=x) (y:=y)) := by
  intro p q h
  refine Section.Hom.ext fun f hx hy => send_injective ?_
  rw [← image_app p f ⟨hx,hy⟩,← image_app q f ⟨hx,hy⟩,h]

theorem image_pull (p : lift (S:=S) x ⟶ lift y) (f : T ⟶ S) :
    Affine.push f.unop.hom (image p) =
      image (S:=T) (x:=Affine.push f.unop.hom x) (y:=Affine.push f.unop.hom y) (p.restrict f) := by
  refine unique_affine (shared_cover (S:=T) (Affine.push f.unop.hom x)
    (Affine.push f.unop.hom y)) _ _ ?_
  intro U g h
  exact (image_app p (g ≫ f) h).trans
    (image_app (S:=T) (x:=Affine.push f.unop.hom x) (y:=Affine.push f.unop.hom y)
      (p.restrict f) g h).symm

theorem image_exists (a : (Bundle.arrows m r).Pt S.unop)
    (s : (Bundle.source m r).app a = x) (t : (Bundle.target m r).app a = y) :
    ∃ p : lift (S:=S) x ⟶ lift y, image p = a := by
  have loc : ∀ {T : Site} (f : T ⟶ S) (hx : Domain x f) (hy : Domain y f),
      ∃ p : chooseChart x f hx ⟶ chooseChart y f hy, send p = Affine.push f.unop.hom a := by
    intro T f hx hy
    refine realize _ ?_ ?_
    · rw [chart_eq,← Regular.push_app,s]
    rw [chart_eq,← Regular.push_app,t]
  let p : lift (S:=S) x ⟶ lift y :=
    { app := fun f hx hy => (loc f hx hy).choose
      natural := fun f hx hy g =>
        (jump_commutes (chart_change x f hx g) (chart_change y f hy g) _ _).mpr (by
          rw [send_pull,(loc f hx hy).choose_spec,
            (loc (g ≫ f) ((Domain x).downward_closed hx g) ((Domain y).downward_closed hy g)).choose_spec]
          rfl) }
  refine ⟨p,unique_affine (shared_cover (S:=S) x y) _ _ ?_⟩
  intro T f h
  exact (image_app p f h).trans (loc f h.1 h.2).choose_spec

end Bundled

end LeanK6.Divisibility.RootComparison.Etale
end
