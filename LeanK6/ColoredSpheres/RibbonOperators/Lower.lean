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

public import LeanK6.ColoredSpheres.RibbonOperators.Atom
public import LeanK6.ColoredSpheres.RibbonOperators.Faithful
public import LeanK6.ColoredSpheres.RibbonOperators.FiberBound
public import LeanK6.Algebra.Double.Semisimple

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Dimension and semisimplicity of any connected full-content diagonal disk quotient -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral
universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]

variable {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)
  (T : Crossing k J) (hs : Function.Involutive (antipode k (A:=J)))
  {A : Type*} [Ring A] [Algebra k A] [Module.Finite k A] 
local notation "D" => J ⊗[k] J
local notation "C" => diagonal e
local notation "𝓣" => T.doubled hs
local notation "B" => DiskAlg C 𝓣
local notation "χ" => diskAct C 𝓣

/-- The map on Q induced by the generators. -/
def generators : J →ₗ[k] B := blocksIn e (fun i => atom C 𝓣 i)

theorem generators_apply (q : B →ₐ[k] A) :
    q.toLinearMap.comp (generators e T hs) =
      blocksIn e (fun i => q.toLinearMap.comp (atom C 𝓣 i)) := by
  ext g
  simp only [generators,blocksIn,LinearMap.comp_apply,LinearMap.sum_apply,map_sum]

/-- The generators embed Q in any quotient in which every color survives. -/
theorem generators_inj (ρ : (D) →ₐ[k] Module.End k A) (q : B →ₐ[k] A)
    (he : Equivariant χ ρ q.toLinearMap) {x : B} (hx : q x ≠ 0)
    (v : Fin n → ℕ) (hp : ∀ i, 0 < v i)
    (hw : ∀ t, scale C 𝓣 t x = weight t v • x) :
    Function.Injective (q.toLinearMap.comp (generators e T hs)) := by
  let f : ∀ i, Module.End k (Fin (d i) → k) →ₗ[k] A :=
    fun i => q.toLinearMap.comp (atom C 𝓣 i)
  have hf (i : Fin n) : Equivariant (endAction (simple e i)) ρ (f i) := by
    intro g z
    exact (congrArg q (atom_equiv C 𝓣 i g z)).trans (he g (atom C 𝓣 i z))
  rw [generators_apply]
  exact blocksIn_inj e ρ f hf hs (fun i => survive C 𝓣 q hx v hp hw i)

/-- The fiber is semisimple, and the generators identify it with Q. -/
theorem disk_semisimple [CharZero k] [IsAlgClosed k] [Nontrivial A] (ht : Function.Surjective (T.doubled hs).drinfeld)
    (ρ : (D) →ₐ[k] Module.End k A) (q : B →ₐ[k] A) (hq : Function.Surjective q)
    (he : Equivariant χ ρ q.toLinearMap) (hc : ScalarInvariants ρ)
    {x : B} (hx : q x ∉ Ring.jacobson A)
    (v : Fin n → ℕ) (hp : ∀ i, 0 < v i)
    (hw : ∀ t, scale C 𝓣 t x = weight t v • x) :
    IsSemisimpleRing A ∧ Function.Bijective (q.toLinearMap.comp (generators e T hs)) := by
  haveI : Module.Finite k J := Module.Finite.of_basis (splitBasis e)
  have h₂ := Crossing.prod_involutive hs
  haveI : IsSemisimpleRing (D) := LeanK6.TraceBounds.semisimple_of_involutive h₂
  have hM := Channel.induced_mul ρ χ q hq he (disk_compat C 𝓣)
  have hB := Channel.induced_braided ρ 𝓣 χ q hq he (disk_braided C 𝓣)
  have hU := Channel.induced_unit ρ χ q he (diskAct_one C 𝓣)
  let p := Ideal.Quotient.mkₐ k (Ring.jacobson A)
  have h0 (a : A) : p a = 0 ↔ a ∈ Ring.jacobson A := Ideal.Quotient.eq_zero_iff_mem
  have hp' : Function.Surjective p := Ideal.Quotient.mkₐ_surjective k _
  haveI : Module.Finite k (A ⧸ Ring.jacobson A) :=
    Module.Finite.of_surjective p.toLinearMap hp'
  obtain ⟨σ,H⟩ := Channel.induced ρ p hp' (fun g a ha =>
    (h0 _).mpr (jacobson_stable ρ hM h₂ g ((h0 _).mp ha)))
  have hd : finrank k (D) = (finrank k J)^2 := by rw [Module.finrank_tensorProduct,← pow_two]
  -- Q embeds in the semisimple quotient, whose dimension is hence maximal
  have hQ : Function.Injective ((p.comp q).toLinearMap.comp (generators e T hs)) :=
    generators_inj e T hs σ (p.comp q) (fun g y => (congrArg p (he g y)).trans (H g (q y)))
      (not_congr (h0 (q x)) |>.mpr hx) v hp hw
  haveI : IsSemisimpleRing A := (Channel.quotient_bound ρ 𝓣 hM h₂ hB hU hc ht).2
    (hd.trans_le (Nat.pow_le_pow_left (LinearMap.finrank_le_finrank_of_injective hQ) _))
  -- the radical vanishes, and the generators identify Q with the fiber
  have hi : Function.Injective (q.toLinearMap.comp (generators e T hs)) :=
    Function.Injective.of_comp (f:=p) hQ
  have hle : finrank k A ≤ finrank k J := by
    have h := Channel.bound_of_semisimple ρ 𝓣 hM h₂ hB hU hc ht
    rw [hd] at h
    exact (Nat.pow_le_pow_iff_left two_ne_zero).mp h
  exact ⟨inferInstance,hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) hle)).mp hi⟩

end RibbonOperators
end LeanK6.ColoredSpheres.Braid

