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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleSection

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

namespace Section.Partial
variable {A : Atlas} {X Y : Section A S} {R : Sieve S}
    (p : Partial X Y R) (f : T ⟶ S) (hx : X.domain f) (hy : Y.domain f)

def read (g : U ⟶ T) (hg : R (g ≫ f)) : (X.obj f hx).pull g ⟶ (Y.obj f hy).pull g :=
  X.change f hx g ≫ p.app (g ≫ f) (X.domain.downward_closed hx g)
    (Y.domain.downward_closed hy g) hg ≫ inv (Y.change f hy g)

theorem read_comp (g : U ⟶ T) (hg : R (g ≫ f)) :
    p.read f hx hy g hg ≫ Y.change f hy g =
      X.change f hx g ≫ p.app (g ≫ f) (X.domain.downward_closed hx g)
        (Y.domain.downward_closed hy g) hg := by
  simp [read]

def compatible : A.Compatible (R.pullback f) (X.obj f hx) (Y.obj f hy) where
  app g hg := p.read f hx hy g hg
  res g hg k := by
    apply (cancel_mono (Y.change f hy (k ≫ g))).mp
    rw [p.read_comp,← Y.cocycle,← Category.assoc,← A.map_comp,p.read_comp,A.map_comp,
      Category.assoc (A.map k (X.change f hx g)),p.natural,← Category.assoc (A.map k (X.change f hx g)),X.cocycle]
    rfl

variable [A.Prestack] (h : R ∈ etaleTopology S)

def extension (h : R ∈ etaleTopology S) : X.obj f hx ⟶ Y.obj f hy :=
  (Atlas.Prestack.glue (A:=A) (etaleTopology.pullback_stable f h) (p.compatible f hx hy)).choose

theorem extension_spec (g : U ⟶ T) (hg : R (g ≫ f)) :
    A.map g (p.extension f hx hy h) = p.read f hx hy g hg :=
  (Atlas.Prestack.glue (A:=A) (etaleTopology.pullback_stable f h) (p.compatible f hx hy)).choose_spec g hg

def global (h : R ∈ etaleTopology S) : Hom X Y where
  app f hx hy := p.extension f hx hy h
  natural f hx hy g := by
    apply Atlas.Separated.unique (A:=A) (etaleTopology.pullback_stable (g ≫ f) h)
    intro V k hk
    rw [A.map_comp,A.map_comp,A.chain,p.extension_spec f hx hy h (k ≫ g) hk,
      p.extension_spec (g ≫ f) _ _ h k hk]
    apply (cancel_mono (Y.change (g ≫ f) (Y.domain.downward_closed hy g) k)).mp
    rw [Category.assoc (p.read _ _ _ _ _),Y.cocycle,p.read_comp,
      Category.assoc (A.map k (X.change f hx g)),p.read_comp,← Category.assoc (A.map k (X.change f hx g)),X.cocycle]
    rfl

theorem global_app (hf : R f) : (p.global h).app f hx hy = p.app f hx hy hf := by
  have e := p.extension_spec f hx hy h (𝟙 T) hf
  simp only [A.unit,read,X.self,Y.self,IsIso.inv_id,Category.id_comp] at e
  exact e.trans (Category.comp_id (p.app f hx hy hf))

end Section.Partial

end LeanK6.Divisibility.RootComparison.Etale
end
