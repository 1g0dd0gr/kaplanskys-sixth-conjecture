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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionForm
public import LeanK6.Moduli.UniversalCurve.CoverCohomology.Cover

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered

namespace Contraction

variable {R U V W : Type} [CommRing R] [CommRing U] [CommRing V] [CommRing W]
  [Algebra R U] [Algebra R V] [Algebra R W]
variable {l : U →ₐ[R] W} {r : V →ₐ[R] W}

structure Pole (l : U →ₐ[R] W) where
  sectionMap : U →ₐ[R] R
  t : U
  zero : sectionMap t = 0
  principal : ∀ x, sectionMap x = 0 → t ∣ x
  invertible : IsUnit (l t)

structure Pencil (l : U →ₐ[R] W) (r : V →ₐ[R] W) extends Pole l where
  n : U
  z : V
  residue : sectionMap n = 1
  glue : l n = l t * r z

namespace Pole

theorem exists_pencil (q : Pole l) (h : Acyclic l r) :
    ∃ x : Pencil l r, x.toPole = q := by
  obtain ⟨u,v,e⟩ := h.coboundary (↑q.invertible.unit⁻¹)
  refine ⟨⟨q,1 + q.t * u,v,?_,?_⟩,rfl⟩
  · simp only [map_add,map_one,map_mul,q.zero,zero_mul,add_zero]
  · rw [map_add,map_one,map_mul,e,mul_add,q.invertible.mul_val_inv,add_comm]

def pencil (q : Pole l) (h : Acyclic l r) : Pencil l r := (q.exists_pencil h).choose

theorem pencil_pole (q : Pole l) (h : Acyclic l r) : (q.pencil h).toPole = q :=
  (q.exists_pencil h).choose_spec

end Pole

namespace Pencil

variable (x : Pencil l r)

theorem coprime : IsCoprime x.n x.t := by
  obtain ⟨u,e⟩ := x.principal (x.n - 1) (by rw [map_sub,x.residue,map_one,sub_self])
  exact ⟨1,-u,by linear_combination e⟩

def near : Homogeneous U := ⟨x.n,x.t,x.coprime⟩

def away : Homogeneous V := .affine x.z

theorem overlap :
    (x.near.push l.toRingHom).Agree (x.away.push r.toRingHom) := by
  change l x.n * r 1 = r x.z * l x.t
  rw [map_one,mul_one,x.glue,mul_comm]

theorem value_at_pole :
    (x.near.push x.sectionMap.toRingHom).Agree .infinity :=
  (Homogeneous.agree_infinity _).mpr x.zero

end Pencil

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
