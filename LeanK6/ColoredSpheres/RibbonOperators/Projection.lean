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

public import LeanK6.ColoredSpheres.RibbonOperators.Residue
public import LeanK6.ColoredSpheres.RibbonOperators.Induced
public import LeanK6.ColoredSpheres.RibbonOperators.Word

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # The invariant projection and residual Hopf action -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Stalk
universe u v w
variable {k : Type u} {R B : Type v} [Field k] [CommRing R] [Ring B] [Algebra k R] [Algebra k B]
  [Algebra R B] [IsScalarTower k R B] (m : Ideal R)
open LeanK6.PeriodMaps.InvariantIntegral
variable {J : Type w} [Ring J] [HopfAlgebra k J] (ρ : J →ₐ[k] Module.End k B)
  (hm : MultActionCompat ρ) (hu : Channel.UnitAction ρ)
  (hinj : Function.Injective (algebraMap R B))
  (hinv : ∀ r : R, algebraMap R B r ∈ RibbonOperators.invSpace ρ)
  (hall : ∀ x ∈ RibbonOperators.invSpace ρ, ∃ r : R, algebraMap R B r = x)

include hm hinv in
theorem linear (g : J) (a : R) (x : B) : ρ g (a • x) = a • ρ g x := by
  let z := ℛ k g
  have h := congrArg (acts ρ x) (sum_counit_smul z)
  simp only [map_sum,map_smul,acts_apply] at h
  rw [Algebra.smul_def,hm]
  have hh (v : J) : ρ v (algebraMap R B a) = counit (R:=k) v • algebraMap R B a := hinv a v
  simp only [hh,smul_mul_assoc,← mul_smul_comm,← Finset.mul_sum]
  rw [h,Algebra.smul_def]

include hm hinv hall hinj in
theorem projection (u : J) (hi : ∀ g : J, g*u = counit (R:=k) g • u) :
    ∃ l : B →ₗ[R] R, ∀ x, algebraMap R B (l x) = ρ u x := by
  have inv (x : B) : ρ u x ∈ RibbonOperators.invSpace ρ := by
    intro g
    rw [← mul_apply_eq_comp,← map_mul,hi,map_smul]
    rfl
  choose f hf using fun x => hall _ (inv x)
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ },hf⟩
  · intro a b
    apply hinj
    rw [hf,map_add,map_add,hf,hf]
  · intro c x
    apply hinj
    rw [hf,linear ρ hm hinv,← hf,Algebra.smul_def,RingHom.id_apply,smul_eq_mul,map_mul]

variable (r : R →ₐ[k] k) (hr : ∀ x, r x = 0 ↔ x ∈ m)
local notation "F" => B ⧸ vert B m
local notation "q" => residue k B m

include hr in
theorem residual_finite [Module.Finite R B] : Module.Finite k (F) := by
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R:=R) (M:=B)
  let W := Submodule.span k (Set.range (fun i => q (v i)))
  have ht : W = ⊤ := by
    apply top_unique
    intro x hx
    clear hx
    obtain ⟨x,rfl⟩ := residue_onto (k:=k) m x
    have h : x ∈ Submodule.span R (Set.range v) := by rw [hv]; trivial
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact Submodule.subset_span (Set.mem_range_self i)
    | zero => rw [map_zero]; exact W.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
    | smul a x _ hx => rw [residue_smul m r hr]; exact W.smul_mem _ hx
  constructor
  rw [← ht]
  exact Submodule.fg_span (Set.finite_range _)

include hm hinv in
theorem residual_action :
    ∃ σ : J →ₐ[k] Module.End k (F), Equivariant ρ σ (residue k B m).toLinearMap := by
  apply Channel.induced ρ q (residue_onto m)
  intro g x hx
  rw [residue_zero] at hx ⊢
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha y _
    rw [linear ρ hm hinv]
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  · intro y z hy hz
    rw [map_add]; exact Submodule.add_mem _ hy hz

include hr in
theorem residual_nontrivial (l : B →ₗ[R] R) (hl : l 1 = 1) : Nontrivial (F) := by
  refine ⟨1,0,?_⟩
  intro h
  have hk := (residue_zero (k:=k) m (1:B)).mp ((map_one (residue k B m)).trans h)
  have kill (x : B) (hx : x ∈ m • (⊤ : Submodule R B)) : r (l x) = 0 := by
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro a ha y _
      rw [map_smul,smul_eq_mul,map_mul,(hr a).mpr ha,zero_mul]
    · intro y z hy hz; rw [map_add,map_add,hy,hz,zero_add]
  have he := kill 1 hk
  rw [hl,map_one] at he
  exact one_ne_zero he

include hr in
theorem residual_positive [CharZero k] [IsAlgClosed k] [Module.Finite k (B ⧸ vert B m)]
    [Nontrivial (B ⧸ vert B m)] (a : R) (ha : a ∉ m) :
    q (algebraMap R B a) ∉ Ring.jacobson (F) := by
  intro h
  have h' := (jacobson_iff_reg k _).mp h 1
  rw [one_mul,Algebra.algebraMap_eq_smul_one,residue_smul m r hr,map_one,map_smul,
    smul_eq_mul] at h'
  exact mul_ne_zero (mt (hr a).mp ha) (reg_idempotent_ne_zero k (1:F) one_ne_zero
    (one_mul _)) h'

end Stalk
end LeanK6.ColoredSpheres.Braid

