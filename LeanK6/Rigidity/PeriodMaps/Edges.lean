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

public import LeanK6.Rigidity.PeriodMaps.Gerbe

@[expose] public section

/-!
# The three boundary maps of the four-point presentation

Starting with two trivalent groups, glue the last marking on each side.
The smoothing power is sent to the chosen peripheral loop, while the
four free markings retain their rotations. We prove that this gives an
injection of the local edge group into the framed four-point group for
all three degenerations, including arbitrary frame corrections at infinity.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Node
open Four

variable {G : Type*} [Group G] {r : ℕ}

theorem mod_power (g : G) (h : g ^ r = 1) (a : ℕ) : g ^ (a % r) = g ^ a := by
  calc
    _ = g ^ (a % r + r * (a / r)) := by rw [pow_add, pow_mul, h, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

variable [NeZero r]

/-- The cyclic character assigning the chosen r-torsion element to a full
turn. This also works for the trivial order r = 1. -/
def cyclic (g : G) (h : g ^ r = 1) : Root r →* G where
  toFun z := g ^ z.toAdd.val
  map_one' := by change g ^ (0 : ZMod r).val = 1; rw [ZMod.val_zero, pow_zero]
  map_mul' x y := by rw [toAdd_mul, ZMod.val_add, mod_power _ h, pow_add]

def full (r : ℕ) : Root r := Multiplicative.ofAdd (1 : ZMod r)

theorem cyclic_full (g : G) (h : g ^ r = 1) : cyclic g h (full r) = g := by
  change g ^ (1 : ZMod r).val = g
  rw [ZMod.val_one_eq_one_mod, mod_power _ h, pow_one]

theorem full_power (z : Root r) : full r ^ z.toAdd.val = z := by
  rw [full, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rfl

/-- Unordered labels have been assigned to the slots of this ordered
partition before applying this map. -/
def leaves (x : Edge (Root r)) : Frames r 4 := ![x.1.1,x.1.2,x.2.1.1,x.2.1.2]

omit [NeZero r] in
theorem leaves_mul (x y : Edge (Root r)) : leaves (x*y) = leaves x * leaves y := by
  funext i
  fin_cases i <;> rfl

omit [NeZero r] in
theorem leaves_one : leaves (1 : Edge (Root r)) = 1 := by
  funext i
  fin_cases i <;> rfl

omit [NeZero r] in
theorem leaves_central (x : Edge (Root r)) (g : Framed r) :
    Commute ((1,leaves x) : Framed r) g := by
  show (1,leaves x) * g = g * (1,leaves x)
  exact Prod.ext ((one_mul _).trans (mul_one _).symm) (mul_comm _ _)

def includeEdge (g : Framed r) (h : g ^ r = 1) : Edge (Root r) →* Framed r where
  toFun x := cyclic g h x.2.2 * (1,leaves x)
  map_one' := by
    change cyclic g h 1 * (1,leaves (1 : Edge (Root r))) = 1
    rw [map_one,one_mul,leaves_one]
    rfl
  map_mul' x y := by
    change cyclic g h (x.2.2 * y.2.2) * (1, leaves (x*y)) = _
    rw [map_mul, leaves_mul,
      show ((1, leaves x * leaves y) : Framed r) = (1,leaves x) * (1,leaves y) by simp]
    exact (leaves_central x (cyclic g h y.2.2)).symm.mul_mul_mul_comm _ _

/-- Clutch the last marking of each trivalent component. -/
def toFour (g : Framed r) (h : g ^ r = 1) :
    (Three (Root r) × Three (Root r)) →* Framed r :=
  (includeEdge g h).comp (join (Root r))

theorem turns_on_left (g : Framed r) (h : g ^ r = 1) (t : Root r) :
    toFour g h ((1,1,t), 1) = cyclic g h t := by
  change cyclic g h (t * 1) * (1, leaves (1 : Edge (Root r))) = _
  rw [mul_one, leaves_one, show ((1,1) : Framed r) = 1 from rfl, mul_one]

theorem turns_on_right (g : Framed r) (h : g ^ r = 1) (t : Root r) :
    toFour g h (1,(1,1,t)) = cyclic g h t := by
  change cyclic g h (1 * t) * (1, leaves (1 : Edge (Root r))) = _
  rw [one_mul, leaves_one, show ((1,1) : Framed r) = 1 from rfl, mul_one]

theorem both_turns (g : Framed r) (h : g ^ r = 1) :
    toFour g h ((1,1,full r),1) = g ∧ toFour g h (1,(1,1,full r)) = g := by
  rw [turns_on_left, turns_on_right, cyclic_full]
  exact ⟨rfl,rfl⟩

/-- A character on the unframed triangle group detecting the seam
implies injectivity even before forgetting the four rotations. -/
theorem injective_of_character (g : Framed r) (h : g ^ r = 1)
    (χ : Triangle r →* Root r) (detect : χ g.1 = full r) :
    Function.Injective (includeEdge g h) := by
  have recover (x : Edge (Root r)) : χ (includeEdge g h x).1 = x.2.2 := by
    change χ (g ^ x.2.2.toAdd.val * (1,leaves x)).1 = x.2.2
    rw [Prod.fst_mul, mul_one]
    change χ (forget r (g ^ x.2.2.toAdd.val)) = _
    rw [map_pow,map_pow, show forget r g = g.1 from rfl, detect, full_power]
  intro x y eq
  have he := (recover x).symm.trans ((congrArg (fun t => χ t.1) eq).trans (recover y))
  change cyclic g h x.2.2 * (1,leaves x) = cyclic g h y.2.2 * (1,leaves y) at eq
  rw [he] at eq
  have hl : leaves x = leaves y := congrArg Prod.snd (mul_left_cancel eq)
  exact Prod.ext (Prod.ext (congrFun hl 0) (congrFun hl 1))
    (Prod.ext (Prod.ext (congrFun hl 2) (congrFun hl 3)) he)

inductive Cusp where
  | zero
  | one
  | infinity

def loop (δ : Frames r 4) : Cusp → Framed r
  | .zero => Four.zero r
  | .one => Four.one r
  | .infinity => Four.infinity r δ

omit [NeZero r] in
theorem loop_power (δ : Frames r 4) (c : Cusp) : loop δ c ^ r = 1 := by
  obtain ⟨ha,hb,hc⟩ := peripheral_powers r δ
  cases c
  · exact ha
  · exact hb
  · exact hc

omit [NeZero r] in
/-- Each of the three seam loops is detected with full order by an
explicit character, including the loop with a central correction. -/
theorem detects_loop (δ : Frames r 4) (c : Cusp) :
    ∃ χ : Triangle r →* Root r, χ (loop δ c).1 = full r := by
  have lift (x y : Root r) : ∃ χ : Triangle r →* Root r, χ (a r) = x ∧ χ (b r) = y :=
    (triangle_lift r x y (root_power r x) (root_power r y) (root_power r (x*y))).exists
  cases c
  · obtain ⟨χ,h,_⟩ := lift (full r) 1
    exact ⟨χ,h⟩
  · obtain ⟨χ,_,h⟩ := lift 1 (full r)
    exact ⟨χ,h⟩
  · obtain ⟨χ,h,k⟩ := lift (full r)⁻¹ 1
    refine ⟨χ,?_⟩
    change χ (a r * b r)⁻¹ = full r
    rw [map_inv,map_mul,h,k,mul_one,inv_inv]

theorem injective_edge (δ : Frames r 4) (c : Cusp) :
    Function.Injective (includeEdge (loop δ c) (loop_power δ c)) := by
  obtain ⟨χ,hχ⟩ := detects_loop δ c
  exact injective_of_character _ _ χ hχ

/-- The only identification made by clutching the two trivalent
components at any of the three points is the antidiagonal rotation. -/
theorem boundary_kernel (δ : Frames r 4) (c : Cusp) :
    (toFour (loop δ c) (loop_power δ c)).ker = (pair (Root r)).relation.range := by
  rw [← join_kernel]
  apply Subgroup.ext
  intro x
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  change includeEdge (loop δ c) (loop_power δ c) (join (Root r) x) = 1 ↔ _
  rw [← map_one (includeEdge (loop δ c) (loop_power δ c))]
  exact (injective_edge δ c).eq_iff

/-- Apply an arbitrary linear monodromy to a smoothing chart. After the four free markings
become trivial, only the number of turns in the smoothing coordinate contributes to
the result. -/
theorem seam_monodromy {M : Type*} [Monoid M] (ρ : Framed r →* M)
    (triv : ∀ t, ρ (1,t) = 1) (δ : Frames r 4) (c : Cusp)
    (x : Three (Root r) × Three (Root r)) :
    ρ (toFour (loop δ c) (loop_power δ c) x) =
       ρ (loop δ c) ^ (x.1.2.2 * x.2.2.2).toAdd.val := by
  change ρ (loop δ c ^ (x.1.2.2 * x.2.2.2).toAdd.val *
    (1,leaves (join (Root r) x))) = _
  rw [map_mul,triv,mul_one,map_pow]

/-- The same simplification holds for the affine period when the four individual turns act
trivially on the coefficients. -/
theorem seam_period {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    (p : Period K (Framed r) E) (mark : ∀ i, p.T (rotation r i) = 1)
    (δ : Frames r 4) (c : Cusp) (x : Three (Root r) × Three (Root r)) :
    p.act (toFour (loop δ c) (loop_power δ c) x) =
      p.act (loop δ c ^ (x.1.2.2 * x.2.2.2).toAdd.val) := by
  rw [← unframe_period r p mark, ← unframe_period r p mark (loop δ c ^ _)]
  congr 1
  change forget r (loop δ c ^ (x.1.2.2 * x.2.2.2).toAdd.val *
    (1,leaves (join (Root r) x))) = _
  rw [map_mul, show forget r (1,leaves (join (Root r) x)) = 1 from rfl, mul_one]

end LeanK6.PeriodMaps.Node
