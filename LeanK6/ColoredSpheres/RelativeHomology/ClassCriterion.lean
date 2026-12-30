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

public import LeanK6.ColoredSpheres.RelativeHomology.ClassLift
public import LeanK6.ColoredSpheres.RelativeHomology.Class

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

noncomputable section
open Module TensorProduct LinearMap
namespace LeanK6.PeriodMaps.Selection
open LeanK6.ColoredSpheres.Bar Unpack
open scoped LeanK6.ColoredSpheres.Bar
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 3600
attribute [local instance low] coeffCommutes tensModule
universe u v w
open LeanK6.ColoredSpheres
variable (k : Type u) (R B : Type v) [Field k] [CommRing R] [Ring B]
  [Algebra k R] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
variable {I : Type w} [Fintype I]
local notation "TC" => targetCycles k B 3
local notation "Q₃" => toClass k R B
local notation "HH" => targetHH k R B 3
local notation "Hk" => ((targetCycles k B 3) ⧸ targetBound k B 3)

def raised (f : Module.End k Hk) : Module.End k HH := f

theorem refine_cycles [Algebra.FiniteType k R] [Module.Finite R B]
    (P : (I → ℕ) → Chains k B 3 → Prop)
    (U : (I → ℕ) → Module.End k TC)
    (hsum : ∀ z : TC, ∃ s : Finset (I → ℕ), ∑ α ∈ s, U α z = z)
    (hp : ∀ α z, P α (U α z).val) :
    ∃ (γ : Type w) (_ : Fintype γ) (z : γ → TC) (shift : γ → I → ℕ),
      Submodule.span R (Set.range fun j => Q₃ (z j)) = ⊤ ∧
      ∀ j, P (shift j) (z j).val := by
  letI := targetHH_finite k R B 3
  obtain ⟨γ,hγ,u,shift,hu⟩ := refine_family k R (toClass k R B) (toClass_onto k R B) U hsum
  exact ⟨γ,hγ,fun j => U (shift j) (u j),shift,hu,fun j => hp (shift j) (u j)⟩

open scoped Classical in
theorem class_eval (P : (I → ℕ) → Chains k B 3 → Prop)
    (π : (I → ℕ) → Module.End k Hk)
    (he : ∀ α β (z : TC), P β z.val → π α ((targetBound k B 3).mkQ z) =
      if α = β then (targetBound k B 3).mkQ z else 0)
    (α β : I → ℕ) (z : TC) (hz : P β z.val) :
    raised k R B (π α) (Q₃ z) = if α = β then Q₃ z else 0 := by
  split
  · next h => exact (he α β z hz).trans (ite_eq_left h)
  · next h => exact (he α β z hz).trans (ite_eq_right h)

open scoped Classical in
theorem class_high [Algebra.FiniteType k R] [Module.Finite R B]
    (P : (I → ℕ) → Chains k B 3 → Prop)
    (U : (I → ℕ) → Module.End k TC)
    (hsum : ∀ z : TC, ∃ s : Finset (I → ℕ), ∑ α ∈ s, U α z = z)
    (hp : ∀ α z, P α (U α z).val)
    (π : (I → ℕ) → Module.End k Hk)
    (he : ∀ α β (z : TC), P β z.val → π α ((targetBound k B 3).mkQ z) =
      if α = β then (targetBound k B 3).mkQ z else 0)
    (a : Ideal R) (hloc : SurjAway a (centralMap k R B 3))
    {ι : Type*} [Fintype ι] (x : ι → R) (d : ι → I → ℕ)
    (hx : Algebra.adjoin k (Set.range x) = ⊤)
    (hfull : ∀ e, (∀ i, 0 < content d e i) → mon x e ∈ a)
    (hshift : ∀ e β (z : TC), P β z.val → P (content d e + β)
      (multiplyCycle k R B (mon x e) z).val) :
    ∃ m, ∀ α : I → ℕ, (∀ i, m ≤ α i) → ∀ z : Chains k B 3,
      P α z → tens k B (differential k B 3) z = 0 → Covered k B R z := by
  obtain ⟨γ,hγ,v,shift,hv,hv'⟩ := refine_cycles k R B P U hsum hp
  let D : Homogeneous (N:=HH) k I ι γ a :=
    { x := x
      d := d
      y := fun j => Q₃ (v j)
      shift := shift
      genR := hx
      genN := hv
      full := hfull
      proj := fun α => raised k R B (π α)
      proj_mon := by
        intro α e j
        rw [toClass_smul]
        have h := class_eval k R B P π he α _ _ (hshift e _ _ (hv' j))
        by_cases eq : α = content d e + shift j
        · rw [ite_eq_left eq]; exact h.trans (ite_eq_left eq)
        · rw [ite_eq_right eq]; exact h.trans (ite_eq_right eq) }
  obtain ⟨m,hm⟩ := highSurj a (centralMap k R B 3) D hloc
  refine ⟨m,?_⟩
  intro α hα z hz hcy
  let u : TC := ⟨z,hcy⟩
  have h : raised k R B (π α) (Q₃ u) = Q₃ u :=
    (class_eval k R B P π he α α u hz).trans (ite_eq_left rfl)
  have hm' : raised k R B (π α) (Q₃ u) ∈ range (centralMap k R B 3) := hm α hα (Q₃ u)
  rw [h] at hm'
  obtain ⟨w,hw⟩ := hm'
  obtain ⟨v,rfl⟩ := (bdR k R B (relD k R B) 3).mkQ_surjective w
  exact ⟨v.val,(Submodule.Quotient.eq (bdR k R B (differential k B) 3)).mp hw.symm⟩

end LeanK6.PeriodMaps.Selection

