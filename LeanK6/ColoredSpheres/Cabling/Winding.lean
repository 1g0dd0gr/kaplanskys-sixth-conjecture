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

public import LeanK6.ColoredSpheres.Cabling.Twisted

@[expose] public section

set_option autoImplicit false

/-! §4.1. Winding numbers of the marks about each other. A pure braid turns
the marks i and j about each other `wind i j` times, and the full twist about
a disk turns every pair of marks in it once. The r-th powers of the twists
therefore have winding numbers divisible by r, so that the winding numbers
modulo r are defined on the group of the twisted sphere. They are the
monodromy of the r-th roots of the differences of the marks. -/
noncomputable section
namespace LeanK6.ColoredSpheres.Braid.DiskBraids.Cable

/-- Winding numbers of ordered pairs of marks. -/
abbrev Pairing (m : ℕ) := Fin m → Fin m → ℤ

variable {m : ℕ}

/-- Relabelling the marks. -/
def relabel (m : ℕ) : Equiv.Perm (Fin m) →* MulAut (Multiplicative (Pairing m)) where
  toFun g := {
    toFun := fun x => Multiplicative.ofAdd fun i j => x.toAdd (g⁻¹ i) (g⁻¹ j)
    invFun := fun x => Multiplicative.ofAdd fun i j => x.toAdd (g i) (g j)
    left_inv := fun x => by
      apply Multiplicative.toAdd.injective
      funext i j
      exact congrArg₂ x.toAdd (g.symm_apply_apply i) (g.symm_apply_apply j)
    right_inv := fun x => by
      apply Multiplicative.toAdd.injective
      funext i j
      exact congrArg₂ x.toAdd (g.apply_symm_apply i) (g.apply_symm_apply j)
    map_mul' := fun _ _ => rfl }
  map_one' := rfl
  map_mul' g h := by
    apply MulEquiv.ext
    intro x
    apply Multiplicative.toAdd.injective
    funext i j
    change x.toAdd ((g*h)⁻¹ i) ((g*h)⁻¹ j) = x.toAdd (h⁻¹ (g⁻¹ i)) (h⁻¹ (g⁻¹ j))
    rw [mul_inv_rev]
    rfl

theorem relabel_apply (g : Equiv.Perm (Fin m)) (x : Pairing m) (i j : Fin m) :
    (relabel m g (Multiplicative.ofAdd x)).toAdd i j = x (g⁻¹ i) (g⁻¹ j) := rfl

/-- The crossing of the marks in the places i and i+1, with its winding. -/
def crossing (m i : ℕ) : Multiplicative (Pairing m) ⋊[relabel m] Equiv.Perm (Fin m) :=
  if h : i+1 < m then
    ⟨Multiplicative.ofAdd fun a b => if a.val = i ∧ b.val = i+1 then 1 else 0,
      Equiv.swap ⟨i,by omega⟩ ⟨i+1,h⟩⟩
  else 1

theorem left_mul (x y : Multiplicative (Pairing m) ⋊[relabel m] Equiv.Perm (Fin m)) (a b : Fin m) :
    (x*y).left.toAdd a b = x.left.toAdd a b + y.left.toAdd (x.right⁻¹ a) (x.right⁻¹ b) := rfl

theorem right_mul (x y : Multiplicative (Pairing m) ⋊[relabel m] Equiv.Perm (Fin m)) (a : Fin m) :
    (x*y).right a = x.right (y.right a) := rfl

theorem right_inv_mul (x y : Multiplicative (Pairing m) ⋊[relabel m] Equiv.Perm (Fin m))
    (a : Fin m) : (x*y).right⁻¹ a = y.right⁻¹ (x.right⁻¹ a) := by
  rw [SemidirectProduct.mul_right,mul_inv_rev]
  rfl

/-- The exchange of the places i and i+1. -/
def jump (i x : ℕ) : ℕ := if x = i then i+1 else if x = i+1 then i else x

/-- One turn of the mark in place i about the mark in place i+1. -/
def pass (i x y : ℕ) : ℤ := if x = i ∧ y = i+1 then 1 else 0

theorem crossing_left {i : ℕ} (h : i+1 < m) (a b : Fin m) :
    (crossing m i).left.toAdd a b = pass i a.val b.val := by
  rw [crossing,dite_eq_left h]
  rfl

theorem crossing_right {i : ℕ} (h : i+1 < m) (a : Fin m) :
    ((crossing m i).right a).val = jump i a.val := by
  rw [crossing,dite_eq_left h]
  change (Equiv.swap (⟨i,_⟩ : Fin m) ⟨i+1,_⟩ a).val = _
  rw [Equiv.swap_apply_def,jump]
  simp only [Fin.ext_iff]
  split_ifs <;> rfl

theorem crossing_inv {i : ℕ} (h : i+1 < m) (a : Fin m) :
    ((crossing m i).right⁻¹ a).val = jump i a.val := by
  have e : (crossing m i).right⁻¹ = (crossing m i).right := by
    rw [crossing,dite_eq_left h]
    exact Equiv.swap_inv _ _
  rw [e,crossing_right h]

theorem jump_far {i j : ℕ} (h : i+1 < j) (x : ℕ) : jump i (jump j x) = jump j (jump i x) := by
  unfold jump
  split_ifs <;> omega

theorem jump_three (i x : ℕ) :
    jump i (jump (i+1) (jump i x)) = jump (i+1) (jump i (jump (i+1) x)) := by
  unfold jump
  split_ifs <;> omega

theorem jump_eq (i x a : ℕ) : jump i x = a ↔ x = jump i a := by
  unfold jump
  split_ifs <;> omega

/-- One turn of the mark in place a about the mark in place b. -/
def mark (a b x y : ℕ) : ℤ := if x = a ∧ y = b then 1 else 0

theorem mark_jump (i a b x y : ℕ) :
    mark a b (jump i x) (jump i y) = mark (jump i a) (jump i b) x y := by
  simp only [mark,jump_eq]

theorem jump_at (i : ℕ) : jump i i = i+1 := by simp [jump]

theorem jump_next (i : ℕ) : jump i (i+1) = i := by simp [jump]

theorem jump_other {i x : ℕ} (h : x ≠ i) (h' : x ≠ i+1) : jump i x = x := by
  rw [jump,ite_eq_right h,ite_eq_right h']

theorem pass_eq (i x y : ℕ) : pass i x y = mark i (i+1) x y := rfl

theorem pass_far {i j : ℕ} (h : i+1 < j) (x y : ℕ) :
    pass i x y + pass j (jump i x) (jump i y) = pass j x y + pass i (jump j x) (jump j y) := by
  simp only [pass_eq,mark_jump]
  rw [jump_other (i := i) (x := j) (by omega) (by omega),
    jump_other (i := i) (x := j+1) (by omega) (by omega),
    jump_other (i := j) (x := i) (by omega) (by omega),
    jump_other (i := j) (x := i+1) (by omega) (by omega),add_comm]

theorem pass_three (i x y : ℕ) :
    pass i x y + pass (i+1) (jump i x) (jump i y) +
        pass i (jump (i+1) (jump i x)) (jump (i+1) (jump i y)) =
      pass (i+1) x y + pass i (jump (i+1) x) (jump (i+1) y) +
        pass (i+1) (jump i (jump (i+1) x)) (jump i (jump (i+1) y)) := by
  simp only [pass_eq,mark_jump]
  rw [jump_next i,jump_other (i := i) (x := i+1+1) (by omega) (by omega),
    jump_other (i := i+1) (x := i) (by omega) (by omega),jump_at (i+1),jump_at i,
    jump_other (i := i) (x := i+1+1) (by omega) (by omega),jump_next (i+1)]
  ring

theorem crossing_relations (m : ℕ) : Relations m (crossing m) where
  small i h := by rw [crossing,dite_eq_right (by omega)]
  far i j h := by
    by_cases hj : j+1 < m
    · have hi : i+1 < m := by omega
      refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) (Equiv.ext fun a => ?_)
      · funext a b
        rw [left_mul,left_mul,crossing_left hi,crossing_left hj,crossing_left hi,crossing_left hj,
          crossing_inv hi,crossing_inv hi,crossing_inv hj,crossing_inv hj]
        exact pass_far h _ _
      · apply Fin.ext
        rw [right_mul,right_mul,crossing_right hi,crossing_right hj,crossing_right hj,
          crossing_right hi]
        exact jump_far h _
    · rw [show crossing m j = 1 by rw [crossing,dite_eq_right hj],mul_one,one_mul]
  three i h := by
    have hi : i+1 < m := by omega
    have hj : i+1+1 < m := by omega
    refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) (Equiv.ext fun a => ?_)
    · funext a b
      rw [left_mul,left_mul,left_mul,left_mul,right_inv_mul,right_inv_mul,right_inv_mul,
        right_inv_mul,crossing_left hi,crossing_left hj,crossing_left hi,crossing_left hj,
        crossing_left hi,crossing_left hj]
      simp only [crossing_inv hi,crossing_inv hj]
      exact pass_three i _ _
    · apply Fin.ext
      rw [right_mul,right_mul,right_mul,right_mul]
      simp only [crossing_right hi,crossing_right hj]
      exact jump_three i _

theorem crossing_square (i : ℕ) : (crossing m i ^ 2).right = 1 := by
  by_cases h : i+1 < m
  · apply Equiv.ext
    intro a
    apply Fin.ext
    rw [pow_two,right_mul,crossing_right h,crossing_right h]
    exact (jump_eq i (jump i a.val) a.val).mpr rfl
  · rw [crossing,dite_eq_right h,one_pow]
    rfl

/-- The windings of a braid with its permutation of the marks. -/
def windings (m : ℕ) : Disk m →* Multiplicative (Pairing m) ⋊[relabel m] Equiv.Perm (Fin m) :=
  (crossing_relations m).lift

theorem windings_gen (i : ℕ) : windings m (gen m i) = crossing m i := (crossing_relations m).lift_gen i

theorem windings_gen_pow (i n : ℕ) : windings m (gen m i ^ n) = crossing m i ^ n := by
  rw [map_pow,windings_gen]

theorem ordered_right {b : Disk m} (h : b ∈ ordered m) : (windings m b).right = 1 := by
  have le : ordered m ≤ (SemidirectProduct.rightHom.comp (windings m)).ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,MonoidHom.mem_ker,MonoidHom.comp_apply,windings_gen_pow]
    exact crossing_square i
  exact MonoidHom.mem_ker.mp (le h)

/-- The winding numbers of a pure braid. -/
def wind (m : ℕ) : ordered m →* Multiplicative (Pairing m) where
  toFun b := (windings m b.val).left
  map_one' := by
    change (windings m 1).left = 1
    rw [map_one]
    rfl
  map_mul' a b := by
    change (windings m (a.val*b.val)).left = _
    rw [map_mul,SemidirectProduct.mul_left,ordered_right a.property,map_one]
    rfl

theorem windings_pure (b : ordered m) : windings m b.val = ⟨wind m b,1⟩ :=
  SemidirectProduct.ext rfl (ordered_right b.property)

/-- Moving the marks by a braid relabels the windings. -/
theorem wind_conj (g : Disk m) (b : ordered m) :
    wind m ⟨g * b.val * g⁻¹,orderedNormal.conj_mem _ b.property g⟩ =
      relabel m (windings m g).right (wind m b) := by
  change (windings m (g * b.val * g⁻¹)).left = _
  rw [map_mul,map_mul,map_inv,windings_pure b]
  generalize windings m g = u
  rw [SemidirectProduct.mul_left,SemidirectProduct.mul_left,SemidirectProduct.mul_right,mul_one,
    SemidirectProduct.inv_left,← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one,
    MulAut.one_apply,mul_comm u.left,mul_assoc,mul_inv_cancel,mul_one]

/-- The pairs containing l with the marks l+1, ..., l+t. -/
def star (l t x y : ℕ) : ℤ :=
  if (x = l ∧ l < y ∧ y ≤ l+t) ∨ (y = l ∧ l < x ∧ x ≤ l+t) then 1 else 0

/-- The pairs of marks between the cuts l and l+t. -/
def block (l t x y : ℕ) : ℤ :=
  if x ≠ y ∧ l ≤ x ∧ x < l+t ∧ l ≤ y ∧ y < l+t then 1 else 0

theorem star_jump (l t x y : ℕ) :
    star (l+1) t (jump l x) (jump l y) =
      if (x = l ∧ l+1 < y ∧ y ≤ l+1+t) ∨ (y = l ∧ l+1 < x ∧ x ≤ l+1+t) then 1 else 0 := by
  have h : ((jump l x = l+1 ∧ l+1 < jump l y ∧ jump l y ≤ l+1+t) ∨
      (jump l y = l+1 ∧ l+1 < jump l x ∧ jump l x ≤ l+1+t)) ↔
      ((x = l ∧ l+1 < y ∧ y ≤ l+1+t) ∨ (y = l ∧ l+1 < x ∧ x ≤ l+1+t)) := by
    unfold jump
    split_ifs <;> omega
  simp only [star,h]

theorem star_succ (l t x y : ℕ) :
    pass l x y + star (l+1) t (jump l x) (jump l y) + pass l (jump l x) (jump l y) =
      star l (t+1) x y := by
  rw [star_jump,pass_eq,pass_eq,mark_jump,jump_at,jump_next]
  unfold mark star
  split_ifs <;> omega

theorem windings_around {l t : ℕ} (h : l+t < m) (x y : Fin m) :
    (windings m (under m l t * over m l t)).left.toAdd x y = star l t x.val y.val := by
  induction t generalizing l x y with
  | zero =>
    rw [under,over,mul_one,map_one]
    change (0 : ℤ) = _
    rw [star,ite_eq_right (by omega)]
  | succ t ih =>
    have hl : l+1 < m := by omega
    rw [show under m l (t+1) * over m l (t+1) =
        gen m l * (under m (l+1) t * over m (l+1) t) * gen m l by
      rw [under,over]; group]
    rw [map_mul,map_mul,windings_gen,left_mul,left_mul,right_inv_mul,right_inv_mul,crossing_left hl,
      crossing_left hl,ordered_right (around_pure m (l+1) t),inv_one]
    change _ + _ + pass l ((crossing m l).right⁻¹ x).val ((crossing m l).right⁻¹ y).val = _
    rw [ih (by omega),crossing_inv hl,crossing_inv hl,star_succ]

theorem wind_twist {l t : ℕ} (h : l+t ≤ m) (x y : Fin m) :
    (windings m (twist m l t)).left.toAdd x y = block l t x.val y.val := by
  induction t generalizing l with
  | zero =>
    rw [twist,map_one]
    change (0 : ℤ) = _
    rw [block,ite_eq_right (by omega)]
  | succ t ih =>
    rw [twist,map_mul,left_mul,windings_around (by omega),ordered_right (around_pure m l t),inv_one]
    change _ + (windings m (twist m (l+1) t)).left.toAdd x y = _
    rw [ih (by omega)]
    unfold star block
    split_ifs <;> omega

variable (r : ℕ)

/-- The windings modulo r on the group of the twisted sphere. -/
def windMod (m r : ℕ) : Twisted m r →* Multiplicative (Fin m → Fin m → ZMod r) :=
  Twisted.lift ((AddMonoidHom.toMultiplicative
    { toFun := fun x i j => (x i j : ZMod r)
      map_zero' := by funext i j; exact Int.cast_zero
      map_add' := fun x y => by funext i j; exact Int.cast_add _ _ }).comp
    ((wind m).comp (MonoidHom.fst _ _))) fun x _ => by
      apply Multiplicative.toAdd.injective
      funext i j
      change r • _ = (0 : ZMod r)
      rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

theorem windMod_mk (x : Motion m) (i j : Fin m) :
    (windMod m r (QuotientGroup.mk' _ x)).toAdd i j = ((wind m x.1).toAdd i j : ZMod r) := rfl

end LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
end
