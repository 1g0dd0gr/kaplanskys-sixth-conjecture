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

public import LeanK6.Moduli.RootStacks.Equations.SewGerbe
public import LeanK6.Rigidity.SphereActions.Refine

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree Moduli.Grafted
open LeanK6.PeriodMaps.Spheres
open Finset

namespace Refinement

variable {m t s n a r : ℕ}
variable {C C' : Tree t} {D D' : Tree s} {G G' : Tree n} {J : Join t s n a}
variable {T T' : Tree m} {M : Type} [CommGroup M]

abbrev ArrayAt (m : ℕ) (M : Type) := Fin m → Fin m → M

def pin (J : Join t s n a) : Fin t := ⟨a,J.mark⟩

def weave (J : Join t s n a) (p : ArrayAt t M) (q : ArrayAt s M) : ArrayAt n M :=
  fun i j => if i ∈ run n a s ∧ j ∈ run n a s then
    (if i = j then p (pin J) (pin J) else (p (pin J) (pin J))⁻¹) * q (J.into i) (J.into j)
  else p (J.out i) (J.out j)

theorem inside (J : Join t s n a) (p : ArrayAt t M) (q : ArrayAt s M)
   {i j : Fin n} (hi : i ∈ run n a s) (hj : j ∈ run n a s) :
    weave J p q i j =
      (if i = j then p (pin J) (pin J) else (p (pin J) (pin J))⁻¹) * q (J.into i) (J.into j) :=
  ite_eq_left ⟨hi,hj⟩

theorem outside (J : Join t s n a) (p : ArrayAt t M) (q : ArrayAt s M)
    {i j : Fin n} (h : ¬(i ∈ run n a s ∧ j ∈ run n a s)) :
    weave J p q i j = p (J.out i) (J.out j) := ite_eq_right h

theorem into_eq (J : Join t s n a) {i j : Fin n} (hi : i ∈ run n a s) (hj : j ∈ run n a s) :
    J.into i = J.into j ↔ i = j :=
  ⟨fun e => Classical.byContradiction fun h => J.into_ne h hi hj e,fun e => congrArg J.into e⟩

theorem out_eq (J : Join t s n a) {i j : Fin n} (h : ¬(i ∈ run n a s ∧ j ∈ run n a s)) :
    J.out i = J.out j ↔ i = j :=
  ⟨fun e => Classical.byContradiction fun v => J.out_ne v h e,fun e => congrArg J.out e⟩

section Nested
variable {l u b : ℕ}
variable (J₁ : Join t s m a) (J₂ : Join m u n (a+b)) (J₃ : Join s u l b)
  (J₄ : Join t l n a)

theorem nested_pin :
    pin J₂ ∈ run m a s ∧ J₁.out (pin J₂) = pin J₁ ∧ J₁.into (pin J₂) = pin J₃ := by
  have := J₃.mark
  simp only [pin,mem_run,Fin.ext_iff,Join.out_val,Join.into_val]
  split_ifs <;> omega

theorem weave_nested (p : ArrayAt t M) (q : ArrayAt s M) (w : ArrayAt u M) :
    weave J₄ p (weave J₃ q w) = weave J₂ (weave J₁ p q) w := by
  funext i j
  obtain ⟨i₁,i₂,i₃,i₄,i₅⟩ := Join.nested_run J₁ J₂ J₃ J₄ i
  obtain ⟨j₁,j₂,j₃,j₄,j₅⟩ := Join.nested_run J₁ J₂ J₃ J₄ j
  by_cases h : i ∈ run n (a+b) u ∧ j ∈ run n (a+b) u
  · have hi := i₁ h.1
    have hj := j₁ h.2
    obtain ⟨d,_,e⟩ := nested_pin J₁ J₂ J₃
    rw [inside _ _ _ hi hj,inside _ _ _ ((i₄ hi).1.mpr h.1) ((j₄ hj).1.mpr h.2)]
    simp only [into_eq J₄ hi hj]
    rw [i₅ h.1,j₅ h.2,inside _ _ _ h.1 h.2,inside _ _ _ d d,
      ite_eq_left rfl,e]
    change (if i = j then p (pin J₁) (pin J₁) else (p (pin J₁) (pin J₁))⁻¹) * _ = _
    split <;> first | exact (mul_assoc _ _ _).symm | rw [mul_inv,mul_assoc]
  rw [outside _ _ _ h]
  by_cases k : i ∈ run n a l ∧ j ∈ run n a l
  · rw [inside _ _ _ k.1 k.2, outside _ _ _ (fun v => h ⟨(i₄ k.1).1.mp v.1,(j₄ k.2).1.mp v.2⟩),
      inside _ _ _ (i₂.mpr k.1) (j₂.mpr k.2)]
    simp only [out_eq J₂ h,(i₄ k.1).2,(j₄ k.2).2]
    rfl
  rw [outside _ _ _ k,outside _ _ _ (fun v => k ⟨i₂.mp v.1,j₂.mp v.2⟩),i₃,j₃]

end Nested


section Disjoint
variable {l u b c : ℕ}
variable (J₁ : Join t s m b) (J₂ : Join m u n a) (J₃ : Join t u l a)
  (J₄ : Join l s n c) (hab : a < b) (hc : c+1 = b+u)

include hab hc
theorem separate_pin :
    pin J₂ ∉ run m b s ∧ pin J₄ ∉ run l a u ∧ J₁.out (pin J₂) = pin J₃ ∧
    J₃.out (pin J₄) = pin J₁ := by
  have := J₃.one
  simp only [pin,mem_run,Fin.ext_iff,Join.out_val]
  split_ifs <;> omega

theorem weave_disjoint (p : ArrayAt t M) (q : ArrayAt s M) (w : ArrayAt u M) :
    weave J₂ (weave J₁ p q) w = weave J₄ (weave J₃ p w) q := by
  funext i j
  obtain ⟨i₁,i₂,i₃,i₄,i₅,i₆⟩ := Join.disjoint_run J₁ J₂ J₃ J₄ hab hc i
  obtain ⟨j₁,j₂,j₃,j₄,j₅,j₆⟩ := Join.disjoint_run J₁ J₂ J₃ J₄ hab hc j
  obtain ⟨v,hv,e,f⟩ := separate_pin J₁ J₂ J₃ J₄ hab hc
  by_cases h : i ∈ run n a u ∧ j ∈ run n a u
  · have k : ¬ (i ∈ run n c s ∧ j ∈ run n c s) := fun b => i₃ ⟨h.1,b.1⟩
    rw [inside J₂ _ _ h.1 h.2,outside J₁ _ _ (fun z => v z.1),e,
      outside J₄ _ _ k,inside J₃ _ _ (i₂.mpr h.1) (j₂.mpr h.2)]
    simp only [out_eq J₄ k,
      i₆ h.1,j₆ h.2]
  rw [outside J₂ _ _ h]
  by_cases k : i ∈ run n c s ∧ j ∈ run n c s
  · rw [inside J₄ _ _ k.1 k.2,outside J₃ _ _ (fun z => hv z.1),f,
      inside J₁ _ _ (i₁.mpr k.1) (j₁.mpr k.2)]
    simp only [out_eq J₂ h,i₅ k.1,j₅ k.2]
  rw [outside J₄ _ _ k,outside J₁ _ _ (fun z => k ⟨i₁.mp z.1,j₁.mp z.2⟩),
    outside J₃ _ _ (fun z => h ⟨i₂.mp z.1,j₂.mp z.2⟩),i₄,j₄]

end Disjoint

end Refinement

end LeanK6.Divisibility.RootAlgebra.Sew
end
