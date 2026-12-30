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
public import LeanK6.Moduli.Stacks.DisjointUnions.Path
public import Mathlib.CategoryTheory.Sigma.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Orbifold.Coproduct

open CategoryTheory
open CategoryTheory.Sigma

variable {ι : Type}

scoped instance sigmaGroupoid (C : ι → Type) [∀ i, Groupoid.{0} (C i)] :
    Groupoid.{0} (Σ i, C i) := by
  apply Groupoid.ofIsIso
  rintro _ _ ⟨f⟩
  exact (CategoryTheory.Sigma.incl (C := C) _).map_isIso f

variable (A : ι → Atlas)

abbrev Obj := Σ i, (A i).Obj
abbrev Arrows := Σ i, Arrow (A i).Obj
abbrev Paths := Σ i, (A i).Orb

def pack (i : ι) (g : Arrow (A i).Obj) : Arrow (Obj A) :=
  ⟨⟨i,g.src⟩,⟨i,g.tgt⟩,SigmaHom.mk g.hom⟩

def unpack : Arrow (Obj A) → Arrows A
  | ⟨_,_,SigmaHom.mk (i := i) f⟩ => ⟨i,⟨_,_,f⟩⟩

theorem unpack_pack (i : ι) (g : Arrow (A i).Obj) :
    unpack A (pack A i g) = ⟨i,g⟩ := rfl

theorem unpack_injective : Function.Injective (unpack A) := by
  apply Function.LeftInverse.injective (g := fun z : Arrows A => pack A z.1 z.2)
  rintro ⟨_,_,g⟩
  cases g
  rfl

@[instance_reducible] def arrowTopology : TopologicalSpace (Arrow (Obj A)) :=
  TopologicalSpace.induced (unpack A) inferInstance

attribute [local instance] arrowTopology

theorem continuous_pack (i : ι) : Continuous (pack A i) :=
  (continuous_induced_rng (f := unpack A)).mpr
    (continuous_sigmaMk (σ := fun j => Arrow (A j).Obj) (i := i))

theorem continuous_unpack : Continuous (unpack A) := continuous_induced_dom

theorem continuous_source : Continuous (Arrow.src (X := Obj A)) := by
  let f : Arrows A → Obj A := fun z => ⟨z.1,z.2.src⟩
  have hf : Continuous f := continuous_sigma fun i => continuous_sigmaMk.comp (A i).source
  have h : Arrow.src (X := Obj A) = f ∘ unpack A := by
    funext g
    rcases g with ⟨_,_,g⟩
    cases g
    rfl
  rw [h]
  exact hf.comp (continuous_unpack A)

theorem continuous_target : Continuous (Arrow.tgt (X := Obj A)) := by
  let f : Arrows A → Obj A := fun z => ⟨z.1,z.2.tgt⟩
  have hf : Continuous f := continuous_sigma fun i => continuous_sigmaMk.comp (A i).target
  have h : Arrow.tgt (X := Obj A) = f ∘ unpack A := by
    funext g
    rcases g with ⟨_,_,g⟩
    cases g
    rfl
  rw [h]
  exact hf.comp (continuous_unpack A)

def atlas : Atlas where
  Obj := Obj A
  arrows := arrowTopology A
  source := continuous_source A
  target := continuous_target A
  unit := continuous_sigma fun i => (continuous_pack A i).comp (A i).unit

def inclusion (i : ι) : Atlas.Map (A i) (atlas A) where
  base := CategoryTheory.Sigma.incl (C := fun j => (A j).Obj) i
  objects := continuous_sigmaMk (σ := fun j => (A j).Obj) (i := i)
  arrows := continuous_pack A i

abbrev embed (i : ι) : (A i).Orb ⥤ (atlas A).Orb := (inclusion A i).induced

def join : Paths A ⥤ (atlas A).Orb :=
  CategoryTheory.Sigma.desc (C := fun i => (A i).Orb) (embed A)

theorem arrow_path {i : ι} {g h : Arrow (A i).Obj}
    (p : Path (pack A i g) (pack A i h)) :
    ∃ q : Path g h, q.map (continuous_pack A i) = p := by
  let u := p.map (continuous_unpack A)
  let q := Part.lift (X := fun j => Arrow (A j).Obj) (i := i) (x := g) (z := h) u
  refine ⟨q,Path.ext (funext fun t => unpack_injective A ?_)⟩
  have hq := Part.map_lift (X := fun j => Arrow (A j).Obj) (i := i) (x := g) (z := h) u
  exact congrArg (fun w : Path (unpack A (pack A i g)) (unpack A (pack A i h)) => w t) hq

end LeanK6.Divisibility.Orbifold.Coproduct
end
