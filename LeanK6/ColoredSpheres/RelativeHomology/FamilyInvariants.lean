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

public import LeanK6.ColoredSpheres.RelativeHomology.FamilyDisk
public import LeanK6.ColoredSpheres.RelativeHomology.NormalizedAveraging

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! Restriction to invariant blocks before quotienting. A compatible
family of functionals on the invariant leaf blocks descends uniquely
to a Haar-normalized functional on all disk tensors. This works for
families of arbitrary cardinality. -/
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
  (F : ∀ i, invSpace (leaf i) →ₗ[k] M)

def follows : Prop :=
  ∀ ⦃i j⦄ (f : P₀.leaf i ≃ₗ[k] P₀.leaf j) (hf : f ∈ P₀.moves i j)
    (x : invSpace (leaf i)),
      F j (onInv (leaf i) (leaf j) f.toLinearMap (hm f hf) x) = F i x

theorem inv_factor (hc : Descends.{u,w} P₀) (h : follows P₀ leaf hm F) :
    ∃! G : P₀.total →ₗ[k] M, ∀ i x, G (P₀.q i x) = F i (P μ (leaf i) x) := by
  apply hc (fun i => (F i).comp (P μ (leaf i)))
  intro i j f hf x
  have e := LinearMap.congr_fun (natural μ (leaf i) (leaf j) f.toLinearMap (hm f hf)) x
  have eq := h f hf (P μ (leaf i) x)
  rw [LinearMap.comp_apply,LinearMap.comp_apply] at e
  rw [e] at eq
  exact eq

include hq in
theorem inv_factor_unique (hc : Descends.{u,w} P₀) (h : follows P₀ leaf hm F) :
    ∃! G : P₀.total →ₗ[k] M, G.comp (act μ.e) = G ∧
      ∀ i (x : invSpace (leaf i)), G (P₀.q i x.val) = F i x := by
  obtain ⟨G,hG,hu⟩ := inv_factor P₀ μ leaf hm F hc h
  refine ⟨G,⟨?_,?_⟩,?_⟩
  · apply hu
    intro i x
    rw [LinearMap.comp_apply,← hq i μ.e x,hG,P_action,μ.eps,one_smul]
  · intro i x
    rw [hG,P_inv]
  · rintro H ⟨hH,hH'⟩
    apply hu
    intro i x
    have e := LinearMap.congr_fun hH (P₀.q i x)
    rw [LinearMap.comp_apply,← hq i μ.e x] at e
    exact e.symm.trans (hH' i (P μ (leaf i) x))

end LeanK6.PeriodMaps.Family

