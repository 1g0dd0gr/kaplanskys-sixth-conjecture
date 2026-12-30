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

public import LeanK6.ColoredSpheres.RibbonOperators.Recover
public import LeanK6.ColoredSpheres.RibbonOperators.Lifted

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # A nonzero radical layer contains the regular module -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

namespace Channel
open LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal
variable {A : Type*} [Ring A] [Algebra k A] (ρ : J →ₐ[k] Module.End k A)
  (T : Crossing k J)
local notation "S" => antipode k (A:=J)

variable {ι : Type*} [Fintype ι] (e : Basis ι k A) (d : ι → A)
  (hd : ∀ i x, reg k A (d i*x) = e.repr x i)
  (hm : MultActionCompat ρ) (hs : Function.Involutive (antipode k (A:=J))) (hb : Braided ρ T) (hu : UnitAction ρ)
variable {F : Type*} [Ring F] [Algebra k F] (σ : J →ₐ[k] Module.End k F)
  (q : F →ₐ[k] A) (hq : Function.Surjective q)
  (he : Equivariant σ ρ q.toLinearMap)
open LeanK6.TraceBounds.AntipodeTrace
variable [Module.Finite k J] [Module.Finite k A] [CharZero k] [Nontrivial A]
  (E : Integral k J) (hc : ScalarInvariants ρ) (ht : Function.Surjective T.drinfeld)

include hd hm hs hb hu E hc ht hq he in
/-- Suppose that the dimension of A is maximal, so that the category of local
A-modules is that of vector spaces and each local module is generated over A by
its invariants. Let K be the kernel of q. By commutativity the right A-module
K/K² is local, and this gives the following expression of its elements. -/
theorem layer_generated (hM : MultActionCompat σ) (hB : Braided σ T)
    (hl : finrank k J ≤ (finrank k A)^2) :
    ∃ a b : ι → F, ∀ x, q x = 0 → x - ∑ i, σ E.e (x * a i) * b i ∈
      RingHom.ker q.toRingHom * RingHom.ker q.toRingHom := by
  obtain ⟨P,hP,hP'⟩ := lift_frame ρ T e d hd σ q hq he hB
  obtain ⟨w,a,b,hw,hw'⟩ := lift_unit ρ e d hd hm hs σ q hq he hc E.e E.eps E.left hM
  have hv : down q J (P*(1-w)) = 0 := by
    rw [map_mul,hP]
    apply (bound ρ T e d hd hm hs hb hu E hc ht).2 hl
    rw [map_sub,map_one,map_sub,probe_one,hw,sub_self]
  refine ⟨a,b,fun x hx => ?_⟩
  have hy := down_square ρ σ q hq he _ hv hx
  rwa [hP',map_sub,probe_one,LinearMap.sub_apply,one_apply_eq_self,hw'] at hy

include hd hm hs hb hu E hc ht hq he in
/-- If K/K² is nonzero, it contains the regular module A, i.e. it has a
nonzero invariant class. -/
theorem layer_invariant (hM : MultActionCompat σ) (hB : Braided σ T)
    (hl : finrank k J ≤ (finrank k A)^2) {z : F} (hz : q z = 0)
    (hz' : z ∉ RingHom.ker q.toRingHom * RingHom.ker q.toRingHom) :
    ∃ x, q x = 0 ∧ x ∉ RingHom.ker q.toRingHom * RingHom.ker q.toRingHom ∧
      ∀ h : J, σ h x = counit (R:=k) h • x := by
  obtain ⟨a,b,H⟩ := layer_generated ρ T e d hd hm hs hb hu σ q hq he E hc ht hM hB hl
  by_contra! hn
  have kill (i : ι) : σ E.e (z * a i) ∈
      RingHom.ker q.toRingHom * RingHom.ker q.toRingHom := by
    by_contra h
    have h0 : q (σ E.e (z * a i)) = 0 := by
      have heq : q (σ E.e (z * a i)) = ρ E.e (q (z * a i)) := he _ _
      rw [heq,map_mul,hz,zero_mul,map_zero]
    obtain ⟨g,hg⟩ := hn _ h0 h
    apply hg
    rw [← mul_apply_eq_comp,← map_mul,E.left,map_smul]
    rfl
  apply hz'
  have h := Submodule.add_mem _ (H z hz) (Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) =>
    Ideal.mul_mem_right (b i) _ (kill i))
  rwa [sub_add_cancel] at h

end Channel
end LeanK6.ColoredSpheres.Braid


