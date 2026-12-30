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

public import LeanK6.LinkInvariants.HeightIntervals.FlipSign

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

open Braiding LeanK6.Statements.Links Layering CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 160000
variable {C : Type}
variable {color : V → C} {D R K L A : V → ℤ} {s s' r r' l l' : List V}
    {es fs : List (Event V)}

open FramingMotion
variable {X' Y' Z' : V → ℝ} {t' : ℝ} {m m' : Move V}

theorem alternatives {i' j' : V} (p : Incident σ v i j) (p' : Incident σ v i' j') :
    (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) := by
  rcases p with ⟨e,f⟩|⟨e,f⟩ <;> rcases p' with ⟨g,h⟩|⟨g,h⟩ <;> simp [e,f,g,h]

variable [Finite V]

theorem along_vertex {p q f g} (hy : Heights σ y) (sh : NoShort σ) (vh : y v ∈ Ioo a b)
    (k : Kind σ y v m) (k' : Kind σ y v m')
    (u : AtMove σ X Y Z t m) (u' : AtMove σ X' Y' Z' t' m')
    (bal : Balance σ y K L A (shift σ y z X Y X' Y') v)
    (P : Picture σ y color K [bare m] s r p) (Q : Picture σ y color L [bare m'] s' r' q)
    (U : Swaps σ y color (elevation σ y z a) s s' f)
    (W : Swaps σ y color (elevation σ y z b) r r' g) : Square A f g p q := by
  obtain ⟨rfl,rfl,_⟩ := on_step P
  obtain ⟨rfl,rfl,_⟩ := on_step Q
  cases k with
  | birth i j hi h₁ h₂ =>
    have e := bal.born hi h₁ h₂
    cases k' with
    | birth i' j' hj =>
      rcases alternatives hi hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · apply fixed_birth P Q U W
        simpa only [shift,relativeCharge_birth y z u,relativeCharge_birth y z u',sub_self,add_zero] using e
      obtain ⟨w,hx,he⟩ := change_birth hy vh.2 u u' W (incident_ne hi sh)
      exact flipped_birth P Q U W hx (by rwa [← he])
    | death _ _ _ a₁ | ascending a₁ => simp [h₁] at a₁
    | descending _ a₂ => simp [h₂] at a₂
  | death i j hi h₁ h₂ =>
    have e := bal.died hi h₁ h₂
    cases k' with
    | death i' j' hj =>
      rcases alternatives hi hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · apply fixed_death P Q U W
        simpa only [shift,relativeCharge_death y z u,relativeCharge_death y z u',sub_self] using e
      obtain ⟨w,hx,he⟩ := change_death hy vh.1 u u' U (incident_ne hi sh)
      exact flipped_death P Q U W hx (by rwa [e])
    | birth _ _ _ a₁ | descending a₁ => simp [h₁] at a₁
    | ascending _ a₂ => simp [h₂] at a₂
  | ascending h₁ h₂ =>
    cases k' with
    | ascending =>
      exact fixed_pass P Q U W (bal.passed (.ascending h₁ h₂)
        (by rw [shift,relativeCharge_pass y z u,relativeCharge_pass y z u',sub_self]))
    | birth _ _ _ a₁ | descending a₁ => simp [h₁] at a₁
    | death _ _ _ _ a₂ => simp [h₂] at a₂
  | descending h₁ h₂ =>
    cases k' with
    | descending =>
      exact fixed_pass P Q U W (bal.passed (.descending h₁ h₂)
        (by rw [shift,relativeCharge_pass y z u,relativeCharge_pass y z u',sub_self]))
    | death _ _ _ a₁ | ascending a₁ => simp [h₁] at a₁
    | birth _ _ _ _ a₂ => simp [h₂] at a₂

end LeanK6.Divisibility.Slabs
end

