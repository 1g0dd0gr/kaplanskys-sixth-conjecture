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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionPole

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

namespace Pencil

variable (x y : Pencil l r)

theorem eliminate (h : Acyclic l r) (a b : R)
    (e : x.sectionMap (algebraMap R U b * y.n - algebraMap R U a * y.t) = 0) :
    ∃ c d : R,
      (algebraMap R U b * y.n - algebraMap R U a * y.t) * x.n =
        (algebraMap R U c * y.n + algebraMap R U d * y.t) * x.t ∧
      x.z * (algebraMap R V b * y.z - algebraMap R V a) =
        algebraMap R V c * y.z + algebraMap R V d := by
  obtain ⟨q,hq⟩ := x.principal _ e
  let c := y.sectionMap (q * x.n)
  obtain ⟨u,hu⟩ := y.principal (q * x.n - algebraMap R U c * y.n) (by
    rw [map_sub,map_mul _ _ y.n,y.residue,y.sectionMap.commutes,mul_one]
    exact sub_self c)
  let v := x.z * (algebraMap R V b * y.z - algebraMap R V a) - algebraMap R V c * y.z
  have he : l u = r v := by
    have e₁ := congrArg l hq
    rw [map_sub,map_mul,map_mul,map_mul,l.commutes,l.commutes,y.glue] at e₁
    have e₂ := congrArg l hu
    rw [map_sub,map_mul,map_mul,map_mul,l.commutes,x.glue,y.glue] at e₂
    dsimp only [v]
    rw [map_sub,map_mul,map_mul,map_sub,map_mul,r.commutes,r.commutes,r.commutes]
    apply y.invertible.mul_right_inj.mp
    linear_combination -r x.z * e₁ - e₂
  obtain ⟨d,hd,kd⟩ := h.constants u v he
  refine ⟨c,d,?_,?_⟩
  · rw [hq,← hd]
    linear_combination x.t * hu
  · rw [← kd]
    dsimp only [v]
    ring

theorem form (h : Acyclic l r) :
    ∃ P : Form R, P.Primitive ∧
      (P.push (algebraMap R U)).eval x.near y.near = 0 ∧
      (P.push (algebraMap R V)).eval x.away y.away = 0 := by
  let a := x.sectionMap y.n
  let b := x.sectionMap y.t
  obtain ⟨c,d,hU,hV⟩ := x.eliminate y h a b (by
    rw [map_sub,map_mul,map_mul,x.sectionMap.commutes,x.sectionMap.commutes]
    exact sub_eq_zero.mpr (mul_comm b a))
  refine ⟨⟨b,-a,-c,-d⟩,?_,?_,?_⟩
  · obtain ⟨u,v,f⟩ := y.coprime.map x.sectionMap.toRingHom
    exact ⟨v,-u,0,0,by dsimp only [a,b]; linear_combination f⟩
  · dsimp only [Form.push,Form.eval,near]
    simp only [map_neg]
    linear_combination hU
  · dsimp only [Form.push,Form.eval,away,Homogeneous.affine]
    simp only [map_neg]
    linear_combination hV

end Pencil

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
