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

public import LeanK6.Moduli.Stacks.EtaleCharts.Sum

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanK6.Divisibility.Algebraic
open Set Filter Topology
open scoped ContDiff

variable {X Y : Affine} {n m : ℕ} {z : (X.prod Y).C}

namespace StandardSmooth
variable (a : StandardSmooth X n (Affine.left z)) (b : StandardSmooth Y m (Affine.right z))

def prodIndex : Fin (n+m) → X.I ⊕ Y.I :=
  Sum.map a.index b.index ∘ finSumFinEquiv.symm

theorem prodIndex_left (i : Fin n) :
    prodIndex a b (finSumFinEquiv (Sum.inl i)) = Sum.inl (a.index i) := by
  simp only [prodIndex,Function.comp_apply,Equiv.symm_apply_apply,Sum.map_inl]

theorem prodIndex_right (i : Fin m) :
    prodIndex a b (finSumFinEquiv (Sum.inr i)) = Sum.inr (b.index i) := by
  simp only [prodIndex,Function.comp_apply,Equiv.symm_apply_apply,Sum.map_inr]

def prodSystem (u : X.I ⊕ Y.I → ℂ) : (Fin (n+m) → ℂ) × (a.eqs.K ⊕ b.eqs.K → ℂ) :=
  (u ∘ prodIndex a b, (Equations.prod a.eqs b.eqs).jacobian u)

theorem prodSystem_left (u : X.I ⊕ Y.I → ℂ) :
    (((prodSystem a b u).1 ∘ fun i => finSumFinEquiv (Sum.inl i)),
      (prodSystem a b u).2 ∘ Sum.inl) =
      ((u ∘ Sum.inl) ∘ a.index,a.eqs.jacobian (u ∘ Sum.inl)) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact congrArg u (prodIndex_left a b i)
  · exact Equations.prod_jac_left a.eqs b.eqs u i

theorem prodSystem_right (u : X.I ⊕ Y.I → ℂ) :
    (((prodSystem a b u).1 ∘ fun i => finSumFinEquiv (Sum.inr i)),
      (prodSystem a b u).2 ∘ Sum.inr) =
      ((u ∘ Sum.inr) ∘ b.index,b.eqs.jacobian (u ∘ Sum.inr)) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact congrArg u (prodIndex_right a b i)
  · exact Equations.prod_jac_right a.eqs b.eqs u i

theorem prodSystem_injective : Function.Injective (prodSystem a b) := by
  intro u v h
  have h₁ : u ∘ Sum.inl = v ∘ Sum.inl := by
    apply a.invertible.injective
    change ((u ∘ Sum.inl) ∘ a.index,a.eqs.jacobian (u ∘ Sum.inl)) =
      ((v ∘ Sum.inl) ∘ a.index,a.eqs.jacobian (v ∘ Sum.inl))
    rw [← prodSystem_left a b u,← prodSystem_left a b v,h]
  have h₂ : u ∘ Sum.inr = v ∘ Sum.inr := by
    apply b.invertible.injective
    change ((u ∘ Sum.inr) ∘ b.index,b.eqs.jacobian (u ∘ Sum.inr)) =
      ((v ∘ Sum.inr) ∘ b.index,b.eqs.jacobian (v ∘ Sum.inr))
    rw [← prodSystem_right a b u,← prodSystem_right a b v,h]
  funext i
  cases i with
  | inl i => exact congrFun h₁ i
  | inr i => exact congrFun h₂ i

theorem prodSystem_surjective : Function.Surjective (prodSystem a b) := by
  rintro ⟨p,q⟩
  obtain ⟨u,hu⟩ := a.invertible.surjective
    (p ∘ fun i => finSumFinEquiv (Sum.inl i), q ∘ Sum.inl)
  obtain ⟨v,hv⟩ := b.invertible.surjective
    (p ∘ fun i => finSumFinEquiv (Sum.inr i), q ∘ Sum.inr)
  let w := Sum.elim u v
  have h₁ := (prodSystem_left a b w).trans hu
  have h₂ := (prodSystem_right a b w).trans hv
  refine ⟨w,Prod.ext (funext fun j => ?_) (funext fun j => ?_)⟩
  · obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective j
    cases i with
    | inl i => exact congrFun (congrArg Prod.fst h₁) i
    | inr i => exact congrFun (congrArg Prod.fst h₂) i
  · cases j with
    | inl i => exact congrFun (congrArg Prod.snd h₁) i
    | inr i => exact congrFun (congrArg Prod.snd h₂) i

def prod : StandardSmooth (X.prod Y) (n+m) z where
  eqs := Equations.prod a.eqs b.eqs
  index := prodIndex a b
  invertible := ⟨prodSystem_injective a b,prodSystem_surjective a b⟩

end StandardSmooth

theorem Smooth.prod (hx : Smooth X n) (hy : Smooth Y m) : Smooth (X.prod Y) (n+m) := by
  intro z
  obtain ⟨a⟩ := hx (Affine.left z)
  obtain ⟨b⟩ := hy (Affine.right z)
  exact ⟨StandardSmooth.prod a b⟩

end LeanK6.Divisibility.Algebraic
end
