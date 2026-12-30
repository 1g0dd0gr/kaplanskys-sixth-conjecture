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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionLine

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

variable {R K : Type} [CommRing R] [Field K] {m : ℕ}
variable {P : Patch m R} {q : P.Needle} {f : R →+* K} {D : Distance m}

namespace Patch

structure Component (P : Patch m R) (K : Type) [Field K] where
  cover : TwoOpens K
  constants : Acyclic cover.l cover.r
  u : P.U →+* cover.U
  v : P.V →+* cover.V
  w : P.W →+* cover.W
  left : ∀ x, w (P.l x) = cover.l (u x)
  right : ∀ y, w (P.r y) = cover.r (v y)

namespace Component

variable (A : Component P K)

theorem glue (x : P.FunctionPair) :
    A.cover.l (A.u x.n) = A.cover.l (A.u x.t) * A.cover.r (A.v x.z) := by
  rw [← A.left,x.glue,map_mul,A.left,A.right]

theorem constant (x : P.FunctionPair) (ht : IsUnit (A.u x.t)) :
    ∃ b : K, A.v x.z = algebraMap K A.cover.V b := by
  have e : A.cover.l ((↑ht.unit⁻¹ : A.cover.U) * A.u x.n) = A.cover.r (A.v x.z) := by
    rw [map_mul,A.glue,← mul_assoc,← map_mul,ht.val_inv_mul,map_one,one_mul]
  obtain ⟨b,_,hb⟩ := A.constants.constants _ _ e
  exact ⟨b,hb⟩

end Component

structure Median (P : Patch m R) (q : P.Needle) (f : R →+* K) extends Component P K where
  x : cover.U
  y : cover.V
  inv : cover.l x * cover.r y = 1
  near : ∃ g : Polynomial K, LineChart x g
  away : ∃ g : Polynomial K, LineChart y g
  center : cover.U →ₐ[K] K
  at_center : ∀ z, center (u z) = f (q.sectionMap z)
  scale : cover.Uˣ
  parameter : u q.t = scale.val * x

namespace Median

variable (M : Median P q f)

theorem origin : M.center M.x = 0 := by
  have h := M.at_center q.t
  rw [M.parameter,map_mul,q.zero,map_zero] at h
  exact (M.scale.isUnit.map M.center).mul_right_inj.mp (h.trans (mul_zero _).symm)

theorem affine (z : P.FunctionPair) (hq : z.toPole = q) :
    ∃ a b : K, a ≠ 0 ∧ M.v z.z = algebraMap K M.cover.V a * M.y + algebraMap K M.cover.V b := by
  obtain ⟨g,hg⟩ := M.near
  let n := (↑M.scale⁻¹ : M.cover.U) * M.u z.n
  let a := M.center n
  have ha : a ≠ 0 := by
    have hr : q.sectionMap z.n = 1 := by rw [← hq]; exact z.residue
    dsimp only [a,n]
    rw [map_mul,M.at_center,hr,map_one,mul_one]
    exact ((M.scale⁻¹).isUnit.map M.center).ne_zero

  obtain ⟨k,hk⟩ := hg.principal M.origin (z:=n - algebraMap K M.cover.U a) (by
    rw [map_sub,M.center.commutes]; exact sub_self a)
  have ht : z.t = q.t := congrArg Pole.t hq
  have hl : M.cover.l n = M.cover.l M.x * M.cover.r (M.v z.z) := by
    dsimp only [n]
    rw [map_mul,M.toComponent.glue,ht,M.parameter,map_mul,← mul_assoc,← mul_assoc,
      ← map_mul,Units.inv_mul,map_one,one_mul]
  have he : M.cover.l k =
      M.cover.r (M.v z.z - algebraMap K M.cover.V a * M.y) := by
    have hr := congrArg M.cover.l hk
    rw [map_sub,hl,M.cover.l.commutes,map_mul] at hr
    rw [map_sub,map_mul,M.cover.r.commutes]
    apply (show IsUnit (M.cover.l M.x) from
      ⟨Units.mkOfMulEqOne _ _ M.inv,rfl⟩).mul_right_inj.mp
    linear_combination -hr + algebraMap K M.cover.W a * M.inv
  obtain ⟨b,_,hb⟩ := M.constants.constants _ _ he
  exact ⟨a,b,ha,by linear_combination hb⟩

end Median

end Patch

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
