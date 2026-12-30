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

public import LeanK6.LinkInvariants.HeightIntervals.Walls

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

namespace LeanK6.Divisibility.Slabs
open LinkPosition Set Filter Topology
open scoped Classical
variable {V : Type*} {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ}
    {i j k v : V} {a b c t u h : ℝ}

open LeanK6.Statements.Links LinkApprox Spatial Framing FramingMotion
variable {C : Type*} {n : ℕ} [NeZero n]
variable {B B' W W' U F : C → Fin n → E3}
    {i j k l : Vertex C n} {D : Type} {col : C → D}

variable {p : MeshState C n}

def applyLinear (T : E3 →ₗ[ℝ] E3) (p : MeshState C n) : MeshState C n :=
  (fun c i => T (p.1 c i),fun c i => T (p.2 c i))

theorem linear_admissible (hp : Admissible p) (T : E3 →ₗ[ℝ] E3) (hi : Function.Injective T) :
    Admissible (applyLinear T p) := by
  refine ⟨hp.count,?_,?_⟩
  · have q (c : C) (t : ℝ) :
        polygonFin ((applyLinear T p).1 c) t = T (polygonFin (p.1 c) t) := by
      simp [polygonFin,polygon,interpolate,blend,repeatVertices,applyLinear]
    intro a b s t e
    simp only [q] at e
    exact hp.embedded a b s t (hi e)
  intro c t
  have u : roundedDirection ((applyLinear T p).1 c) t = T (roundedDirection (p.1 c) t) := by
    simp [roundedDirection_cell,velocity,edgeVector,applyLinear,blend]
  have v : roundedField ((applyLinear T p).2 c) t = T (roundedField (p.2 c) t) := by
    simp [roundedField_cell,repeatVertices,applyLinear,blend]
  rw [u,v]
  have e : ![T (roundedDirection (p.1 c) t),T (roundedField (p.2 c) t)] =
      T ∘ ![roundedDirection (p.1 c) t,roundedField (p.2 c) t] := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact (hp.framed c t).map' _ (LinearMap.ker_eq_bot.mpr hi)

def shear (k l : Fin 3) (t : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun x := x + (t * x l) • EuclideanSpace.single k (1 : ℝ)
  map_add' x y := by
    simp only [PiLp.add_apply,mul_add,add_smul]
    abel
  map_smul' a x := by
    simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,smul_add,smul_smul]
    rw [mul_left_comm t]

theorem shear_other (k l u : Fin 3) (h : u ≠ k) (t : ℝ) (x : E3) :
    shear k l t x u = x u := by
  simp [shear,h]

theorem shear_self (k l : Fin 3) (t : ℝ) (x : E3) :
    shear k l t x k = x k + t * x l := by simp [shear]

theorem shear_inj (k l : Fin 3) (h : l ≠ k) (t : ℝ) : Function.Injective (shear k l t) := by
  intro x y e
  have hz := congrArg (fun p : E3 => p l) e
  rw [shear_other _ _ _ h,shear_other _ _ _ h] at hz
  change x + (t * x l) • _ = y + (t * y l) • _ at e
  rw [hz] at e
  exact add_right_cancel e

omit [NeZero n] in
theorem continuous_shear (p : MeshState C n) (k l : Fin 3) :
    Continuous fun t => applyLinear (shear k l t) p := by
  unfold applyLinear shear
  dsimp
  fun_prop

variable [Finite C]

theorem shear_decision {u v : Fin 3} {p : MeshState C n} (a : Admissible p)
    (h : v ≠ u) (k : 1 ≠ u) (t : ℝ) (e : Determined (applyLinear (shear u v t) p) col) :
    Determined p col := by
  let f := fun s => applyLinear (shear u v s) p
  have h0 : f 0 = p := by simp [f,applyLinear,shear]
  have eq (t : ℝ) (i : Vertex C n) : above (f t) i = above p i := by
    simp only [above,f,applyLinear,yCoord,shear_other _ _ _ k]
  refine deform_decision (isPreconnected_range (continuous_shear p u v)) ?_ ?_
    (show p ∈ Set.range f from ⟨0,h0⟩) ⟨t,rfl⟩ e
  · rintro _ ⟨s,rfl⟩
    exact linear_admissible a _ (shear_inj _ _ h s)
  rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ i
  intro g
  exact (eq t i).trans ((eq s i).symm.trans g)

end LeanK6.Divisibility.Slabs
end

