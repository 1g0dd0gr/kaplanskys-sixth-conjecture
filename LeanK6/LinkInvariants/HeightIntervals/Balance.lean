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

public import LeanK6.LinkInvariants.HeightIntervals.Cuts
public import LeanK6.LinkInvariants.FramingMotion.Events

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

open FramingMotion
variable {K L A q : V → ℤ} {m m' : Move V} {X' Y' Z' : V → ℝ} {t' : ℝ}

def flux (σ : Equiv.Perm V) (y : V → ℝ) (A : V → ℤ) (i : V) :=
  if up σ y i then A i else -A i

def placed (σ : Equiv.Perm V) (y : V → ℝ) (K : V → ℤ) (v : V) :=
  (if up σ y v then K v else 0) + (if up σ y (σ.symm v) then 0 else K (σ.symm v))

def Balance (σ : Equiv.Perm V) (y : V → ℝ) (K L A q : V → ℤ) (v : V) : Prop :=
  flux σ y A v - flux σ y A (σ.symm v) = placed σ y L v - placed σ y K v - q v

def shift (σ : Equiv.Perm V) (y z X Y X' Y' : V → ℝ) (v : V) : ℤ :=
  relativeCharge σ y z X Y v - relativeCharge σ y z X' Y' v

inductive Kind (σ : Equiv.Perm V) (y : V → ℝ) (v : V) : Move V → Prop where
  | birth (i j : V) (hi : Incident σ v i j)
      (p : up σ y (σ.symm v) = false) (n : up σ y v = true) : Kind σ y v (.birth v i j)
  | death (i j : V) (hi : Incident σ v i j)
      (p : up σ y (σ.symm v) = true) (n : up σ y v = false) : Kind σ y v (.death v i j)
  | ascending (p : up σ y (σ.symm v) = true) (n : up σ y v = true) :
      Kind σ y v (.pass v (σ.symm v) v)
  | descending (p : up σ y (σ.symm v) = false) (n : up σ y v = false) :
      Kind σ y v (.pass v v (σ.symm v))

theorem sort_vertex (w : AtMove σ X Y Z t m) (ev : m.vertex = some v) (u : up σ Y = up σ y) :
    Kind σ y v m := by
  have he : ∀ v, Y v = t → Y (σ (σ.symm v)) = t :=
    fun _ ht => by rw [σ.apply_symm_apply,ht]
  have eu (i : V) : up σ y i = up σ Y i := congrFun u.symm i
  cases w with
  | birth v' i j ht a hi hj =>
    have e : v' = v := Option.some.inj ev
    subst v'
    apply Kind.birth _ _ a
    · rw [eu]
      rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hi.up_end (he _ ht)
      exact hj.up_end (he _ ht)
    rw [eu]
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hj.up_start ht
    exact hi.up_start ht
  | death v' i j ht a hi hj =>
    have e : v' = v := Option.some.inj ev
    subst v'
    apply Kind.death _ _ a
    · rw [eu]
      rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hi.up_end (he _ ht)
      exact hj.up_end (he _ ht)
    rw [eu]
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hj.up_start ht
    exact hi.up_start ht
  | pass v' i j ht a hi hj =>
    have e : v' = v := Option.some.inj ev
    subst v'
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .ascending ((eu _).trans (hi.up_end (he _ ht))) ((eu _).trans (hj.up_start ht))
    exact .descending ((eu _).trans (hj.up_end (he _ ht))) ((eu _).trans (hi.up_start ht))
  | cross => contradiction

namespace Balance

variable (bal : Balance σ y K L A q v)
include bal

theorem born (a : Incident σ v i j) (p : up σ y (σ.symm v) = false) (n : up σ y v = true) :
    K i + K j + (A i + A j) + q v = L i + L j := by
  simp only [Balance,flux,placed,p,n,↓reduceIte,Bool.false_eq_true] at bal
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem died (a : Incident σ v i j) (p : up σ y (σ.symm v) = true) (n : up σ y v = false) :
    A i + A j = q v := by
  simp only [Balance,flux,placed,p,n,↓reduceIte,Bool.false_eq_true] at bal
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem passed (s : Kind σ y v (.pass v i j)) (h : q v = 0) :
    K j + A j = A i + L j := by
  cases s with
  | ascending p n | descending p n =>
    simp [Balance,flux,placed,p,n,h] at bal
    omega

end Balance

end LeanK6.Divisibility.Slabs
end

