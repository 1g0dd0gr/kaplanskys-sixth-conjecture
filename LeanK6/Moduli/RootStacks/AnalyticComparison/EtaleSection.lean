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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleChart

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

structure Section (A : Atlas) (S : Site) where
  domain : Sieve S
  cover : domain ∈ etaleTopology S
  obj : ∀ {T : Site} (f : T ⟶ S), domain f → A.Obj T
  change : ∀ {T U : Site} (f : T ⟶ S) (hf : domain f) (g : U ⟶ T),
    (obj f hf).pull g ⟶ obj (g ≫ f) (domain.downward_closed hf g)
  self : ∀ {T : Site} (f : T ⟶ S) (hf : domain f), change f hf (𝟙 T) = 𝟙 _
  cocycle : ∀ {T U V : Site} (f : T ⟶ S) (hf : domain f) (g : U ⟶ T) (k : V ⟶ U),
    A.map k (change f hf g) ≫ change (g ≫ f) (domain.downward_closed hf g) k =
      change f hf (k ≫ g)

namespace Section
variable {A : Atlas} (X Y : Section A S)

def restrict (f : T ⟶ S) : Section A T where
  domain := X.domain.pullback f
  cover := etaleTopology.pullback_stable f X.cover
  obj g h := X.obj (g ≫ f) h
  change g h k := X.change (g ≫ f) h k
  self g h := X.self (g ≫ f) h
  cocycle g h k l := X.cocycle (g ≫ f) h k l

def single (x : A.Obj S) : Section A S where
  domain := ⊤
  cover := etaleTopology.top_mem S
  obj f _ := x.pull f
  change _ _ _ := 𝟙 _
  self _ _ := rfl
  cocycle _ _ _ _ := by rw [A.map_id,Category.id_comp]; rfl

theorem restrict_id : X.restrict (𝟙 S) = X := rfl
theorem restrict_comp (f : T ⟶ S) (g : U ⟶ T) :
    (X.restrict f).restrict g = X.restrict (g ≫ f) := rfl

structure Hom where
  app : ∀ {T : Site} (f : T ⟶ S) (hx : X.domain f) (hy : Y.domain f), X.obj f hx ⟶ Y.obj f hy
  natural : ∀ {T U : Site} (f : T ⟶ S) (hx : X.domain f) (hy : Y.domain f) (g : U ⟶ T),
    A.map g (app f hx hy) ≫ Y.change f hy g =
      X.change f hx g ≫ app (g ≫ f) (X.domain.downward_closed hx g) (Y.domain.downward_closed hy g)

structure Partial (R : Sieve S) where
  app : ∀ {T : Site} (f : T ⟶ S) (hx : X.domain f) (hy : Y.domain f), R f → (X.obj f hx ⟶ Y.obj f hy)
  natural : ∀ {T U : Site} (f : T ⟶ S) (hx : X.domain f) (hy : Y.domain f) (hr : R f) (g : U ⟶ T),
    A.map g (app f hx hy hr) ≫ Y.change f hy g =
      X.change f hx g ≫ app (g ≫ f) (X.domain.downward_closed hx g)
        (Y.domain.downward_closed hy g) (R.downward_closed hr g)

namespace Hom
variable {X Y}

@[ext] theorem ext {p q : Hom X Y} (h : ∀ {T : Site} (f : T ⟶ S)
    (hx : X.domain f) (hy : Y.domain f), p.app f hx hy = q.app f hx hy) : p = q := by
  cases p
  cases q
  congr
  exact funext (fun _ => funext fun f => funext fun hx => funext fun hy => h f hx hy)

theorem ext_cover [A.Separated] {R : Sieve S} (hR : R ∈ etaleTopology S) {p q : Hom X Y}
    (h : ∀ {T : Site} (f : T ⟶ S) (hx : X.domain f) (hy : Y.domain f), R f →
      p.app f hx hy = q.app f hx hy) : p = q := by
  refine ext fun f hx hy => Atlas.Separated.unique (A:=A) (etaleTopology.pullback_stable f hR)
    _ _ (fun g hg => ?_)
  rw [← cancel_mono (Y.change f hy g),p.natural,q.natural,h _ _ _ hg]

def id (X : Section A S) : Hom X X where
  app _ _ _ := 𝟙 _
  natural _ _ _ _ := by rw [A.map_id,Category.id_comp,Category.comp_id]

def inverse (p : Hom X Y) : Hom Y X where
  app f hy hx := inv (p.app f hx hy)
  natural f hy hx g := by
    rw [A.map_inv]
    apply (cancel_epi (A.map g (p.app f hx hy))).mp
    rw [IsIso.hom_inv_id_assoc,← Category.assoc,p.natural,Category.assoc,
      IsIso.hom_inv_id,Category.comp_id]

def restrict (p : Hom X Y) (f : T ⟶ S) : Hom (X.restrict f) (Y.restrict f) where
  app g hx hy := p.app (g ≫ f) hx hy
  natural g hx hy k := p.natural (g ≫ f) hx hy k

end Hom
end Section

end LeanK6.Divisibility.RootComparison.Etale
end
