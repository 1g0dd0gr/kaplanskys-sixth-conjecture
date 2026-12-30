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

public import LeanK6.ColoredSpheres.RelativeHomology.FamilyAction
public import LeanK6.ColoredSpheres.RelativeHomology.Coefficients

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
Primitive functions on varying tensor blocks descend simultaneously over all words,
preserving evaluated germ differences and the readings along every path.
-/
noncomputable section
open Module TensorProduct
namespace LeanK6.PeriodMaps.Family
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 3500
universe u v w
variable {k : Type u} [Field k]
open LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.TraceBounds.AntipodeTrace InvariantIntegral
variable {J : Type v} [Ring J] [HopfAlgebra k J]
  (P₀ : Pieces k) (μ : Integral k J)
  (leaf : ∀ i, J →ₐ[k] Module.End k (P₀.leaf i))
  (act : J →ₐ[k] Module.End k P₀.total)
  (hq : ∀ i, Equivariant (leaf i) act (P₀.q i))
  (hm : ∀ {i j} (f : P₀.leaf i ≃ₗ[k] P₀.leaf j), f ∈ P₀.moves i j →
    Equivariant (leaf i) (leaf j) f.toLinearMap)
  {M : Type w} [AddCommGroup M] [Module k M]

open Atlas
variable {X : Type*} [TopologicalSpace X]

def ofPrimitive {V : Type*} [AddCommGroup V] (f : X → V) : Form X V X where
  U _ := Set.univ
  op _ := isOpen_univ
  cov x := ⟨x,Set.mem_univ _⟩
  g _ x := Multiplicative.ofAdd (f x)
  trans _ _ _ _ _ := Filter.Eventually.of_forall (fun _ => by rw [mul_inv_cancel,mul_inv_cancel])

theorem ofPrimitive_read {V : Type*} [AddCommGroup V] (f : X → V) {x y : X} (p : Path x y) :
    Form.read (ofPrimitive f) p = f y - f x := by
  rw [Form.read,(ofPrimitive f).in_chart p x (fun _ => Set.mem_univ _)]
  exact (sub_eq_neg_add _ _).symm

variable (Ψ : X → ∀ i, invSpace (leaf i) →ₗ[k] M)
  (h : ∀ x, follows P₀ leaf hm (Ψ x))
  (hc : Descends.{u,w} P₀)

def liftAt (x : X) : P₀.total →ₗ[k] M :=
  (inv_factor P₀ μ leaf hm (Ψ x) hc (h x)).exists.choose

theorem liftAt_apply (x : X) (i : P₀.index) (y : P₀.leaf i) :
    liftAt P₀ μ leaf hm Ψ h hc x (P₀.q i y) = Ψ x i (P μ (leaf i) y) :=
  (inv_factor P₀ μ leaf hm (Ψ x) hc (h x)).exists.choose_spec i y

theorem liftAt_inv (x : X) (i : P₀.index) (y : invSpace (leaf i)) :
    liftAt P₀ μ leaf hm Ψ h hc x (P₀.q i y.val) = Ψ x i y := by
  rw [liftAt_apply,P_inv]

def lifted : Form X (P₀.total →ₗ[k] M) X :=
  ofPrimitive (liftAt P₀ μ leaf hm Ψ h hc)

theorem lifted_read {x y : X} (p : Path x y) (i : P₀.index) (z : invSpace (leaf i)) :
    Form.read (lifted P₀ μ leaf hm Ψ h hc) p (P₀.q i z.val) = Ψ y i z - Ψ x i z := by
  rw [lifted,ofPrimitive_read,LinearMap.sub_apply,liftAt_inv,liftAt_inv]

include hq in
theorem liftAt_haar (x : X) :
    (liftAt P₀ μ leaf hm Ψ h hc x).comp (act μ.e) = liftAt P₀ μ leaf hm Ψ h hc x := by
  apply hc.ext P₀
  intro i y
  rw [LinearMap.comp_apply,← hq i μ.e y,liftAt_apply,P_action,μ.eps,one_smul,liftAt_apply]

end LeanK6.PeriodMaps.Family

