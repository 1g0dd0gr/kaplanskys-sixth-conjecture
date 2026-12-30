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

public import LeanK6.ColoredSpheres.Cabling.Band
public import LeanK6.Rigidity.PeriodMaps.Four
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

@[expose] public section

/-! §4.2. The ordered motions of three marks in a disk. A homomorphism on
them is given by the two twists about adjacent marks and a central value
for the full twist. The symmetric group records the order of the marks
during a motion, and the values on all orders are prescribed at once. -/
noncomputable section
namespace LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open DihedralGroup

variable {G : Type*} [Group G]

/-- Read a function on the orders of the marks after a further motion. -/
def after (G : Type*) [Group G] : DihedralGroup 3 →* MulAut (DihedralGroup 3 → G) where
  toFun s :=
    { toFun := fun f x => f (x*s)
      invFun := fun f x => f (x*s⁻¹)
      left_inv := fun f => funext fun x => congrArg f (inv_mul_cancel_right x s)
      right_inv := fun f => funext fun x => congrArg f (mul_inv_cancel_right x s)
      map_mul' := fun _ _ => rfl }
  map_one' := MulEquiv.ext fun f => funext fun x => congrArg f (mul_one x)
  map_mul' s t := MulEquiv.ext fun f => funext fun x => congrArg f (mul_assoc x s t).symm

abbrev Orders (G : Type*) [Group G] := (DihedralGroup 3 → G) ⋊[after G] DihedralGroup 3

/-- The two adjacent crossings, on each of the six orders. -/
def firstCross (x y z : G) : DihedralGroup 3 → G
  | .r i => if i = 2 then (y*x)⁻¹*z else 1
  | .sr i => if i = 0 then x else if i = 1 then 1 else y

def secondCross (x y z : G) : DihedralGroup 3 → G
  | .r i => if i = 1 then (x*y)⁻¹*z else 1
  | .sr i => if i = 0 then 1 else if i = 1 then y else x

def orderLetter (x y z : G) (i : ℕ) : Orders G :=
  if i = 0 then ⟨firstCross x y z,sr 0⟩ else if i = 1 then ⟨secondCross x y z,sr 1⟩ else 1

theorem order_letters (x y z : G) (hx : Commute x z) (hy : Commute y z) :
    Relations 3 (orderLetter x y z) where
  small i h := by
    rw [orderLetter,ite_eq_right (by omega),ite_eq_right (by omega)]
  far i j h := by
    rw [show orderLetter x y z j = 1 by
      rw [orderLetter,ite_eq_right (by omega),ite_eq_right (by omega)]]
    exact Commute.one_right _
  three i h := by
    obtain rfl : i = 0 := by omega
    have e₀ : orderLetter x y z 0 = ⟨firstCross x y z,sr 0⟩ := rfl
    have e₁ : orderLetter x y z (0+1) = ⟨secondCross x y z,sr 1⟩ := rfl
    rw [e₀,e₁]
    apply SemidirectProduct.ext
    · funext w
      change firstCross x y z w * secondCross x y z (w*sr 0) *
          firstCross x y z (w*(sr 0*sr 1)) =
        secondCross x y z w * firstCross x y z (w*sr 1) *
          secondCross x y z (w*(sr 1*sr 0))
      have u : (y*x)⁻¹*z = x⁻¹*(y⁻¹*z) := by rw [mul_inv_rev,mul_assoc]
      have v : (x*y)⁻¹*z = y⁻¹*(x⁻¹*z) := by rw [mul_inv_rev,mul_assoc]
      have cx : z*x = x*z := hx.eq.symm
      have cy : z*y = y*z := hy.eq.symm
      rcases w with i|i <;> fin_cases i
      · change (1:G)*1*1 = 1*1*1
        rfl
      · change 1*x*((y*x)⁻¹*z) = (x*y)⁻¹*z*x*1
        rw [u,v,one_mul,mul_one,mul_inv_cancel_left,mul_assoc,mul_assoc,cx,inv_mul_cancel_left]
      · change (y*x)⁻¹*z*y*1 = 1*y*((x*y)⁻¹*z)
        rw [u,v,one_mul,mul_one,mul_inv_cancel_left,mul_assoc,mul_assoc,cy,inv_mul_cancel_left]
      · change x*1*1 = 1*1*x
        simp only [mul_one,one_mul]
      · change 1*1*y = y*1*1
        simp only [mul_one,one_mul]
      · change y*((x*y)⁻¹*z)*x = x*((y*x)⁻¹*z)*y
        rw [u,v,mul_inv_cancel_left,mul_inv_cancel_left,mul_assoc,mul_assoc,cx,cy,
          inv_mul_cancel_left,inv_mul_cancel_left]
    · change sr 0 * sr 1 * sr 0 = sr 1 * sr 0 * sr 1
      decide

variable (x y z : G) (hx : Commute x z) (hy : Commute y z)

def orderAction : Disk 3 →* Orders G := (order_letters x y z hx hy).lift

theorem order_right (b : ordered 3) : (orderAction x y z hx hy b.val).right = 1 := by
  let f : Disk 3 →* DihedralGroup 3 := SemidirectProduct.rightHom.comp (orderAction x y z hx hy)
  have h : ordered 3 ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,MonoidHom.mem_ker,map_pow]
    have e : f (gen 3 i) = (orderLetter x y z i).right := by
      change (orderAction x y z hx hy (gen 3 i)).right = _
      rw [orderAction,Relations.lift_gen]
    rw [e,orderLetter]
    split_ifs
    · change sr 0 ^ 2 = 1
      decide
    · change sr 1 ^ 2 = 1
      decide
    · exact one_pow 2
  exact h b.property

/-- The homomorphism on ordered motions of three marks with prescribed
values on the adjacent twists and a central value on the full twist. -/
def ofThree : ordered 3 →* G where
  toFun b := (orderAction x y z hx hy b.val).left 1
  map_one' := by rw [OneMemClass.coe_one,map_one]; rfl
  map_mul' b c := by
    rw [Subgroup.coe_mul,map_mul]
    change (orderAction x y z hx hy b.val).left 1 *
      (orderAction x y z hx hy c.val).left (1*(orderAction x y z hx hy b.val).right) = _
    rw [order_right,mul_one]

local notation "Φ" => orderAction x y z hx hy

theorem order_gen (i : ℕ) : Φ (gen 3 i) = orderLetter x y z i := Relations.lift_gen _ _

theorem order_left (a b : Disk 3) (w : DihedralGroup 3) :
    (Φ (a*b)).left w = (Φ a).left w * (Φ b).left (w*(Φ a).right) := by
  rw [map_mul]
  rfl

theorem first_square (w : DihedralGroup 3) :
    (Φ (gen 3 0 ^ 2)).left w = firstCross x y z w * firstCross x y z (w*sr 0) := by
  rw [pow_two,order_left,order_gen]
  rfl

theorem second_square (w : DihedralGroup 3) :
    (Φ (gen 3 1 ^ 2)).left w = secondCross x y z w * secondCross x y z (w*sr 1) := by
  rw [pow_two,order_left,order_gen]
  rfl

theorem full_word : twist 3 0 3 = gen 3 0 * (gen 3 1 ^ 2 * (gen 3 0 * gen 3 1 ^ 2)) := by
  simp only [twist,under,over,mul_one,one_mul,Nat.zero_add,pow_two,mul_assoc]

/-- The full twist has the same value on every order of the marks. -/
theorem full_value (w : DihedralGroup 3) : (Φ (twist 3 0 3)).left w = z := by
  have u : (y*x)⁻¹*z = x⁻¹*(y⁻¹*z) := by rw [mul_inv_rev,mul_assoc]
  have v : (x*y)⁻¹*z = y⁻¹*(x⁻¹*z) := by rw [mul_inv_rev,mul_assoc]
  have cx : z*x = x*z := hx.eq.symm
  have cy : z*y = y*z := hy.eq.symm
  rw [full_word,order_left,order_left,order_left,order_gen,second_square,second_square]
  rcases w with i|i <;> fin_cases i
  · change 1*((1*((x*y)⁻¹*z))*(x*(1*y))) = z
    rw [v,one_mul,one_mul,one_mul,mul_assoc,mul_assoc,← mul_assoc z,cx,mul_assoc x,
      inv_mul_cancel_left,cy,inv_mul_cancel_left]
  · change 1*((x*1)*(y*((x*y)⁻¹*z*1))) = z
    rw [v,one_mul,mul_one,mul_one,mul_inv_cancel_left,mul_inv_cancel_left]
  · change (y*x)⁻¹*z*((y*1)*(1*(1*x))) = z
    rw [u,one_mul,one_mul,mul_one,mul_assoc,mul_assoc,← mul_assoc z,cy,mul_assoc y,
      inv_mul_cancel_left,cx,inv_mul_cancel_left]
  · change x*((1*y)*(1*(1*((x*y)⁻¹*z)))) = z
    rw [v,one_mul,one_mul,one_mul,mul_inv_cancel_left,mul_inv_cancel_left]
  · change 1*((1*x)*((y*x)⁻¹*z*(y*1))) = z
    rw [u,one_mul,one_mul,mul_one,mul_assoc,mul_assoc,cy,inv_mul_cancel_left,mul_inv_cancel_left]
  · change y*(((x*y)⁻¹*z*1)*(1*(x*1))) = z
    rw [v,one_mul,mul_one,mul_one,mul_assoc,mul_assoc,cx,inv_mul_cancel_left,mul_inv_cancel_left]

theorem ofThree_first :
    ofThree x y z hx hy ⟨gen 3 0 ^ 2,gen_sq 0⟩ = x := by
  change (Φ (gen 3 0 ^ 2)).left 1 = x
  rw [first_square]
  exact one_mul x

theorem ofThree_second :
    ofThree x y z hx hy ⟨gen 3 1 ^ 2,gen_sq 1⟩ = y := by
  change (Φ (gen 3 1 ^ 2)).left 1 = y
  rw [second_square]
  exact one_mul y

theorem ofThree_full :
    ofThree x y z hx hy ⟨twist 3 0 3,twist_pure _ _ _⟩ = z := full_value x y z hx hy 1

/-- Every full twist about a disk goes to an element whose r-th power is
one, provided this holds for the values at the three boundary points. -/
theorem ofThree_round {r : ℕ} (px : x ^ r = 1) (py : y ^ r = 1)
    (pxy : (x*y) ^ r = 1) (pz : z ^ r = 1) {b : ordered 3} (hb : b ∈ round 3) :
    ofThree x y z hx hy b ^ r = 1 := by
  have cz : Commute (x*y)⁻¹ z := (hx.mul_left hy).inv_left
  have cz' : Commute (y*x)⁻¹ z := (hy.mul_left hx).inv_left
  have pu : ((x*y)⁻¹*z) ^ r = 1 := by rw [cz.mul_pow,inv_pow,pxy,pz,inv_one,one_mul]
  have pyx : (y*x) ^ r = 1 := by
    have e : y*x = x⁻¹*(x*y)*x⁻¹⁻¹ := by rw [inv_mul_cancel_left,inv_inv]
    rw [e,conj_pow,pxy,mul_one,mul_inv_cancel]
  have pv : ((y*x)⁻¹*z) ^ r = 1 := by rw [cz'.mul_pow,inv_pow,pyx,pz,inv_one,one_mul]
  have twists (l t : ℕ) (h : l+t ≤ 3) (w : DihedralGroup 3) :
      ((Φ (twist 3 l t)).left w) ^ r = 1 := by
    have small (l : ℕ) : (Φ (twist 3 l 0)).left w = 1 := by
      change (Φ 1).left w = 1
      rw [map_one]; rfl
    have single (l : ℕ) : twist 3 l 1 = 1 := by simp only [twist,under,over,mul_one]
    match t, h with
    | 0, _ => rw [small,one_pow]
    | 1, _ => rw [single]; change ((Φ 1).left w) ^ r = 1; rw [map_one]; exact one_pow r
    | 2, h =>
      rw [twist_two]
      obtain rfl|rfl : l = 0 ∨ l = 1 := by omega
      · rw [first_square]
        rcases w with i|i <;> fin_cases i
        · change (1*x) ^ r = 1; rwa [one_mul]
        · change (1*y) ^ r = 1; rwa [one_mul]
        · change ((y*x)⁻¹*z*1) ^ r = 1; rwa [mul_one]
        · change (x*1) ^ r = 1; rwa [mul_one]
        · change (1*((y*x)⁻¹*z)) ^ r = 1; rwa [one_mul]
        · change (y*1) ^ r = 1; rwa [mul_one]
      · rw [second_square]
        rcases w with i|i <;> fin_cases i
        · change (1*y) ^ r = 1; rwa [one_mul]
        · change ((x*y)⁻¹*z*1) ^ r = 1; rwa [mul_one]
        · change (1*x) ^ r = 1; rwa [one_mul]
        · change (1*((x*y)⁻¹*z)) ^ r = 1; rwa [one_mul]
        · change (y*1) ^ r = 1; rwa [mul_one]
        · change (x*1) ^ r = 1; rwa [mul_one]
    | 3, h =>
      obtain rfl : l = 0 := by omega
      rw [full_value]
      exact pz
  obtain ⟨g,l,t,h,e⟩ := hb
  have straight : (Φ (twist 3 l t)).right = 1 :=
    order_right x y z hx hy ⟨twist 3 l t,twist_pure _ _ _⟩
  have back : (Φ g⁻¹).left (Φ g).right = ((Φ g).left 1)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    have q := order_left x y z hx hy g g⁻¹ 1
    rw [mul_inv_cancel,map_one,one_mul] at q
    exact q.symm
  change ((Φ b.val).left 1) ^ r = 1
  rw [e,order_left,order_left,one_mul,one_mul,map_mul]
  change ((Φ g).left 1 * (Φ (twist 3 l t)).left (Φ g).right *
    (Φ g⁻¹).left ((Φ g).right * (Φ (twist 3 l t)).right)) ^ r = 1
  rw [straight,mul_one,back,conj_pow,twists l t h,mul_one,mul_inv_cancel]

end LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
end
