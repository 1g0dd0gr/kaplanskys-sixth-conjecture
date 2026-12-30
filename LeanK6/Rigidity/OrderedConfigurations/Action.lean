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

public import LeanK6.Rigidity.OrderedConfigurations.Weights
public import LeanK6.Rigidity.SphereActions.Open

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 6200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Ordered
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo SphericalChart
open LeanK6.PeriodMaps.Puncture.Forget
open scoped Classical

variable {m n r : ℕ}

open LeanK6.PeriodMaps.Spheres

def route (m : ℕ) : Equiv.Perm (Fin (m+1)) →* MulAut (Fin (m+1) → Disk m) where
  toFun π := {
    toFun := fun f j => f (π⁻¹ j)
    invFun := fun f j => f (π j)
    left_inv := fun f => funext fun j => congrArg f (π.symm_apply_apply j)
    right_inv := fun f => funext fun j => congrArg f (π.apply_symm_apply j)
    map_mul' := fun _ _ => rfl }
  map_one' := rfl
  map_mul' π σ := by
    apply MulEquiv.ext
    intro f
    funext j
    change f ((π * σ)⁻¹ j) = _
    rw [mul_inv_rev]
    rfl

abbrev Wreath (m : ℕ) :=
  (Fin (m+1) → Disk m) ⋊[route m] Equiv.Perm (Fin (m+1))

def step (m i : ℕ) : Wreath m :=
  ⟨fun j => if i < m then weight m i j.val else 1,positions (m+1) (gen (m+1) i)⟩

theorem step_left {i : ℕ} (hi : i < m) (j : Fin (m+1)) :
    (step m i).left j = weight m i j.val := ite_eq_left hi

theorem step_jump {i : ℕ} (hi : i < m) (j : Fin (m+1)) :
    ((step m i).right⁻¹ j).val = jump i j.val := by
  change ((positions (m+1) (gen (m+1) i))⁻¹ j).val = _
  rw [← windings_right,windings_gen]
  exact crossing_inv (by omega) _

theorem step_none {i : ℕ} (hi : m ≤ i) : step m i = 1 := by
  apply SemidirectProduct.ext
  · exact funext fun _ => ite_eq_right (by omega)
  · change positions (m+1) (gen (m+1) i) = 1
    rw [(relations _).small _ (by omega),map_one]

theorem wreath_mul (x y : Wreath m) (k : Fin (m+1)) :
    (x * y).left k = x.left k * y.left (x.right⁻¹ k) := rfl

theorem wreath_three (x y z : Wreath m) (k : Fin (m+1)) :
    (x * y * z).left k = x.left k * y.left (x.right⁻¹ k) * z.left (y.right⁻¹ (x.right⁻¹ k)) := by
  rw [wreath_mul,wreath_mul,SemidirectProduct.mul_right,mul_inv_rev]
  rfl

theorem step_laws (m : ℕ) : Relations (m+1) (step m) where
  small _ h := step_none (by omega)
  far i j h := by
    by_cases hj : j < m
    · have hi : i < m := by omega
      apply SemidirectProduct.ext
      · funext k
        simp only [wreath_mul,step_left hi,step_left hj,step_jump hi,step_jump hj]
        exact weight_far h hj _
      · have e := congrArg (positions (m+1)) ((relations _).far i j h)
        simp only [map_mul] at e
        exact e
    · rw [step_none (by omega : m ≤ j),mul_one,one_mul]
  three i h := by
    have hi : i < m := by omega
    have hj : i+1 < m := by omega
    apply SemidirectProduct.ext
    · funext k
      simp only [wreath_three,step_left hi,step_left hj,step_jump hi,step_jump hj]
      exact weight_three hj (by omega)
    · have e := congrArg (positions (m+1)) ((relations _).three i h)
      simp only [map_mul] at e
      exact e

def strand (m : ℕ) : Disk (m+1) →* Wreath m := (step_laws m).lift

theorem strand_proj (x : Disk (m+1)) : (strand m x).right = positions (m+1) x := by
  induction x using disk_induction with
  | one => rw [map_one,map_one]; rfl
  | atom i => rw [strand,(step_laws _).lift_gen]; rfl
  | mul x y hx hy => rw [map_mul,map_mul,SemidirectProduct.mul_right,hx,hy]
  | inv x hx => rw [map_inv,map_inv,SemidirectProduct.inv_right,hx]

def carry (x : Disk (m+1)) (k : Fin (m+1)) : Disk m := (strand m x).left k

theorem carry_mul (x y : Disk (m+1)) (k : Fin (m+1)) :
    carry (x*y) k = carry x k * carry y ((positions (m+1) x)⁻¹ k) := by
  rw [carry,map_mul,wreath_mul,strand_proj]
  rfl

theorem carry_one (k : Fin (m+1)) : carry 1 k = 1 := by rw [carry,map_one]; rfl

theorem carry_generator {i : ℕ} (hi : i < m) (k : Fin (m+1)) :
    carry (gen (m+1) i) k = weight m i k.val := by
  rw [carry,strand,(step_laws _).lift_gen,step_left hi]

theorem step_index {i : ℕ} (hi : i < m) (k : Fin (m+1)) :
    ((positions (m+1) (gen (m+1) i))⁻¹ k).val = jump i k.val := step_jump hi k

theorem carry_pure {x : Disk (m+1)} (hx : x ∈ ordered (m+1)) (y : Disk (m+1))
    (k : Fin (m+1)) : carry (x*y) k = carry x k * carry y k := by
  rw [carry_mul,ordered_positions hx]; rfl

theorem carry_conj (u : Disk (m+1)) {x : Disk (m+1)} (hx : x ∈ ordered (m+1))
    (k : Fin (m+1)) :
    carry (u*x*u⁻¹) k = carry u k * carry x ((positions _ u)⁻¹ k) * (carry u k)⁻¹ := by
  have h := carry_mul u u⁻¹ k
  rw [mul_inv_cancel,carry_one,eq_comm,mul_eq_one_iff_eq_inv] at h
  rw [mul_assoc,carry_mul,carry_pure hx,← mul_assoc]
  rw [h,inv_inv]

end LeanK6.Divisibility.Ordered
end

