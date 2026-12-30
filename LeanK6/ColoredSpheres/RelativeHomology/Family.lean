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

public import LeanK6.ColoredSpheres.RibbonOperators.Quot

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! A simultaneous presentation for disk quotients. Every permitted
change of a leaf block has a specified linear equivalence. Target
universes are kept explicit for complex-valued evaluations. -/
noncomputable section
open Module TensorProduct
namespace LeanK6.PeriodMaps.Family
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 3500
universe u v w
variable {k : Type u} [Field k]

structure Pieces (k : Type u) [Field k] where
  index : Type
  leaf : index → Type u
  [group : ∀ i, AddCommGroup (leaf i)]
  [space : ∀ i, Module k (leaf i)]
  total : Type u
  [add : AddCommGroup total]
  [modl : Module k total]
  q : ∀ i, leaf i →ₗ[k] total
  moves : ∀ i j, Set (leaf i ≃ₗ[k] leaf j)
  stay : ∀ i, LinearEquiv.refl k (leaf i) ∈ moves i i
  pass : ∀ {i j} {f : leaf i ≃ₗ[k] leaf j}, f ∈ moves i j → ∀ x, q j (f x) = q i x

attribute [instance] Pieces.group Pieces.space Pieces.add Pieces.modl

variable (P Q : Pieces k)

def compatible {M : Type v} [AddCommGroup M] [Module k M]
    (F : ∀ i, P.leaf i →ₗ[k] M) : Prop :=
  ∀ ⦃i j⦄ (f : P.leaf i ≃ₗ[k] P.leaf j), f ∈ P.moves i j → ∀ x, F j (f x) = F i x

def Descends : Prop :=
  ∀ {M : Type v} [AddCommGroup M] [Module k M] (F : ∀ i, P.leaf i →ₗ[k] M), compatible P F →
    ∃! a : P.total →ₗ[k] M, ∀ i x, a (P.q i x) = F i x

theorem Descends.ext (h : Descends.{u,v} P) {M : Type v} [AddCommGroup M] [Module k M]
    {a b : P.total →ₗ[k] M} (hab : ∀ i x, a (P.q i x) = b (P.q i x)) : a = b := by
  have hb : compatible P (fun i => b.comp (P.q i)) := by
    intro i j f hf x
    exact congrArg b (P.pass hf x)
  exact (h _ hb).unique hab (fun _ _ => rfl)

def prod : Pieces k where
  index := P.index × Q.index
  leaf i := P.leaf i.1 ⊗[k] Q.leaf i.2
  total := P.total ⊗[k] Q.total
  q i := TensorProduct.map (P.q i.1) (Q.q i.2)
  moves i j := {h | ∃ f ∈ P.moves i.1 j.1, ∃ g ∈ Q.moves i.2 j.2,
    h = TensorProduct.congr f g}
  stay i := by
    refine ⟨_,P.stay i.1,_,Q.stay i.2,?_⟩
    apply LinearEquiv.toLinearMap_injective
    ext x y
    exact (TensorProduct.congr_tmul (LinearEquiv.refl k (P.leaf i.1)) (LinearEquiv.refl k (Q.leaf i.2)) x y).symm
  pass := by
    rintro ⟨i,s⟩ ⟨j,t⟩ h ⟨f,hf,g,hg,rfl⟩ x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y =>
      rw [TensorProduct.congr_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
        P.pass hf,Q.pass hg]

theorem together {i j : P.index} {a b : Q.index}
    {f : P.leaf i ≃ₗ[k] P.leaf j} {g : Q.leaf a ≃ₗ[k] Q.leaf b}
    (hf : f ∈ P.moves i j) (hg : g ∈ Q.moves a b) :
    TensorProduct.congr f g ∈ (prod P Q).moves (i,a) (j,b) :=
  ⟨f,hf,g,hg,rfl⟩

end LeanK6.PeriodMaps.Family

