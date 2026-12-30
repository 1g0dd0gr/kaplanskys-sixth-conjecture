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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.RepresentableMaps
public import LeanK6.Moduli.Stacks.StacksOverSchemes.Atlas

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
open scoped CategoryTheory.Prod Classical
set_option synthInstance.maxSize 7000

universe u v

def point : Affine where
  I := Fin 0
  J := Fin 0
  eqn := Fin.elim0

def pointC : point.C := ⟨0,fun j => Fin.elim0 j⟩

theorem point_smooth : Smooth point 0 := by
  intro x
  let e : Equations point x :=
    { K := Fin 0
      row := id
      den := 1
      nonzero := by simp [PolynomialData.value]
      coeff := fun _ _ => 0
      factor := fun i => Fin.elim0 i }
  refine ⟨e,id,fun a b _ => ?_,fun p => ⟨p.1,?_⟩⟩
  · exact funext fun i => Fin.elim0 i
  · exact Prod.ext rfl (funext fun i => Fin.elim0 i)

variable {P : Presentation} {X : Space.{u,v}}

def Space.constant (h : X.Coherent) (x : X.fiber ℂ) : Family X point where
  obj {K} _ _ _ := (X.pull (Algebra.ofId ℂ K)).obj x
  base {K L} _ _ _ _ φ _ := RepresentableFamilies.transition x (Algebra.ofId ℂ K) φ
    (Algebra.ofId ℂ L) (Subsingleton.elim _ _)
  unit := by
    intro K _ _ t
    exact RepresentableFamilies.transition_unit h x _ _
  chain := by
    intro K L M _ _ _ _ _ _ φ ψ t
    exact RepresentableFamilies.transition_comp h x _ φ ψ _ _ _ _ _

theorem Space.constant_at (h : X.Coherent) (x : X.fiber ℂ) (z : point.C) :
    Nonempty ((Space.constant h x).obj z ⟶ x) :=
  ⟨(X.unit ℂ).app x⟩

namespace Chart

variable (c : Chart P X)

def points : P.Obj ⥤ X.fiber ℂ where
  obj x := c.atlas.obj (P.point x)
  map f := c.decode (P.raw f) (P.raw_s f) (P.raw_t f)
  map_id x := c.decode_id (P.point x)
  map_comp f g := c.decode_comp _ _ (P.raw_s f) (P.raw_t f) (P.raw_s g) (P.raw_t g)

def fullyFaithful : c.points.FullyFaithful where
  preimage {x y} f := P.arrow (c.encode (x:=P.point x) (y:=P.point y) f) (c.s _) (c.t _)
  map_preimage {x y} f := c.decode_encode (x:=P.point x) (y:=P.point y) f
  preimage_map f := Subtype.ext (c.encode_decode _ (P.raw_s f) (P.raw_t f))

theorem essential (h : X.Coherent) (hc : Covers c.atlas) : c.points.EssSurj := by
  constructor
  intro x
  obtain ⟨R⟩ := hc point 0 point_smooth (Space.constant h x)
  obtain ⟨w,_⟩ := R.surj pointC
  obtain ⟨e⟩ := Space.constant_at h x (R.p.map w)
  exact ⟨P.point.symm (R.z.map w),⟨asIso (R.iso.app w ≫ e)⟩⟩

def equivalence (h : X.Coherent) (hc : Covers c.atlas) : P.Obj ≌ X.fiber ℂ :=
  letI : c.points.IsEquivalence :=
    ⟨c.fullyFaithful.faithful,c.fullyFaithful.full,c.essential h hc⟩
  c.points.asEquivalence

end Chart

end LeanK6.Divisibility.Algebraic.Fibered
end
