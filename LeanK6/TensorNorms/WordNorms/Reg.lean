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

public import LeanK6.TensorNorms.ValuedFields.UltraPolynomial

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Polynomial dependence in affine coordinates -/
noncomputable section
namespace LeanK6.Power.Half.Double
open MvPolynomial

variable {G τ K : Type*} [CommRing K]

def Reg (enc : G → τ → K) (f : G → K) : Prop :=
  ∃ P : MvPolynomial τ K, ∀ g, f g = MvPolynomial.eval (enc g) P

namespace Reg
variable {enc : G → τ → K} {f h : G → K}

theorem const (c : K) : Reg enc (fun _ => c) := ⟨C c,fun _ => by rw [eval_C]⟩

theorem coord (i : τ) : Reg enc (fun g => enc g i) := ⟨X i,fun _ => by rw [eval_X]⟩

theorem add (a : Reg enc f) (b : Reg enc h) : Reg enc (fun g => f g + h g) := by
  obtain ⟨P,hP⟩ := a
  obtain ⟨Q,hQ⟩ := b
  exact ⟨P+Q,fun g => by simp only [hP,hQ,map_add]⟩

theorem neg (a : Reg enc f) : Reg enc (fun g => -f g) := by
  obtain ⟨P,hP⟩ := a
  exact ⟨C (-1)*P,fun g => by simp only [hP,map_mul,eval_C,neg_one_mul]⟩

theorem sub (a : Reg enc f) (b : Reg enc h) : Reg enc (fun g => f g - h g) := by
  simp only [sub_eq_add_neg]
  exact a.add b.neg

theorem mul (a : Reg enc f) (b : Reg enc h) : Reg enc (fun g => f g * h g) := by
  obtain ⟨P,hP⟩ := a
  obtain ⟨Q,hQ⟩ := b
  exact ⟨P*Q,fun g => by simp only [hP,hQ,map_mul]⟩

theorem sum {I : Type*} (s : Finset I) (f : G → I → K)
    (h : ∀ i ∈ s, Reg enc (fun g => f g i)) :
    Reg enc (fun g => ∑ i ∈ s, f g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (enc := enc) (0:K)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem cong (a : Reg enc f) (e : ∀ g, f g = h g) : Reg enc h := (funext e) ▸ a

end Reg
end LeanK6.Power.Half.Double
