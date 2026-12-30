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

public import LeanK6.ColoredSpheres.RibbonOperators.Scale

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! Distinct multidegrees in characteristic zero are separated by one
two-valued color scale. This gives joint weight selectors on arbitrary
possibly infinite-dimensional k-spaces. No diagonalisability on the full
ambient space is needed for the first result. -/
noncomputable section
open Module LinearMap
namespace LeanK6.PeriodMaps.Selection
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3600
universe u v w
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I]
variable {V : Type w} [AddCommGroup V] [Module k V]
variable (A : (I → k) → Module.End k V) (α : I → ℕ)

theorem distinct {β : I → ℕ} (h : α ≠ β) :
    ∃ t : I → k, RibbonOperators.weight t α ≠ RibbonOperators.weight t β := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let t : I → k := fun j => if j = i then 2 else 1
  have eval (a : I → ℕ) : RibbonOperators.weight t a = ((2:ℕ)^(a i) : ℕ) := by
    unfold RibbonOperators.weight
    rw [Finset.prod_eq_single i]
    · simp [t]
    · intro j _ hj
      simp [t,hj]
    · simp
  refine ⟨t,?_⟩
  rw [eval,eval]
  exact fun e => hi (Nat.pow_right_injective (a:=2) (by decide) (Nat.cast_injective (R:=k) e))

def fiber : Submodule k V where
  carrier := {x | ∀ t, A t x = RibbonOperators.weight t α • x}
  zero_mem' := by intro t; simp
  add_mem' := by
    intro x y hx hy t
    rw [map_add,hx t,hy t,smul_add]
  smul_mem' := by
    intro c x hx t
    rw [map_smul,hx t,smul_comm]

def exceptAt : Submodule k V :=
  Submodule.span k {x | ∃ β : I → ℕ, α ≠ β ∧ x ∈ fiber A β}

def Filter (F : Module.End k V) : Prop :=
  ∀ β : I → ℕ, ∃ c : k, (α = β → c = 1) ∧ ∀ x ∈ fiber A β, F x = c • x

theorem Filter.id : Filter A α LinearMap.id :=
  fun _ => ⟨1,fun _ => rfl,fun x _ => (one_smul k x).symm⟩

theorem Filter.comp {F G : Module.End k V} (hf : Filter A α F) (hg : Filter A α G) :
    Filter A α (F.comp G) := by
  intro β
  obtain ⟨c,hc,fc⟩ := hf β
  obtain ⟨d,hd,gd⟩ := hg β
  refine ⟨d*c,fun h => by rw [hc h,hd h,mul_one],?_⟩
  intro x hx
  rw [comp_apply,gd x hx,map_smul,fc x hx,mul_smul]

theorem eliminate (z : V) (hz : z ∈ exceptAt A α) :
    ∃ F : Module.End k V, Filter A α F ∧
      ∀ G : Module.End k V, Filter A α G → F (G z) = 0 := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨β,hne,hb⟩ := hx
    obtain ⟨t,ht⟩ := distinct (k:=k) α hne
    let a := RibbonOperators.weight t α
    let b := RibbonOperators.weight t β
    let F : Module.End k V := (a-b)⁻¹ • (A t - b • LinearMap.id)
    have hF (δ : I → ℕ) (y : V) (hy : y ∈ fiber A δ) :
        F y = ((a-b)⁻¹ * (RibbonOperators.weight t δ - b)) • y := by
      simp only [F,LinearMap.smul_apply,LinearMap.sub_apply,id_apply,hy t,sub_smul,mul_smul]
    refine ⟨F,fun δ => ⟨_,?_,hF δ⟩,?_⟩
    · rintro rfl
      exact inv_mul_cancel₀ (sub_ne_zero.mpr ht)
    · intro G hG
      obtain ⟨c,_,hc⟩ := hG β
      rw [hc x hb,map_smul,hF β x hb,show RibbonOperators.weight t β = b from rfl,
        sub_self,mul_zero,zero_smul,smul_zero]
  | zero => exact ⟨LinearMap.id,Filter.id A α,fun G _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨F,hF,hx⟩ := hx
    obtain ⟨G,hG,hy⟩ := hy
    refine ⟨G.comp F,Filter.comp A α hG hF,?_⟩
    intro H hH
    rw [comp_apply,map_add,map_add,hx H hH,zero_add]
    exact hy _ (Filter.comp A α hF hH)
  | smul a z _ ih =>
    obtain ⟨F,hF,hz⟩ := ih
    exact ⟨F,hF,fun G hG => by rw [map_smul,map_smul,hz G hG,smul_zero]⟩

theorem disjoint : Disjoint (fiber A α) (exceptAt A α) := by
  apply Submodule.disjoint_def.mpr
  intro z hz hout
  obtain ⟨F,hF,kill⟩ := eliminate A α z hout
  obtain ⟨c,hc,h⟩ := hF α
  have he := kill _ (Filter.id A α)
  rwa [id_apply,h z hz,hc rfl,one_smul] at he

theorem retraction :
    ∃ G : V ⧸ exceptAt A α →ₗ[k] fiber A α,
      G.comp ((exceptAt A α).mkQ.comp (fiber A α).subtype) = LinearMap.id := by
  apply LinearMap.exists_leftInverse_of_injective
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  have hm : z.val ∈ exceptAt A α := (Submodule.Quotient.mk_eq_zero _).mp hz
  exact Subtype.ext (Submodule.disjoint_def.mp (disjoint A α) z.val z.property hm)

def take : Module.End k V :=
  (fiber A α).subtype.comp ((retraction A α).choose.comp (exceptAt A α).mkQ)

theorem take_mem (z : V) : take A α z ∈ fiber A α :=
  ((retraction A α).choose ((exceptAt A α).mkQ z)).property

theorem take_eq (z : V) (hz : z ∈ fiber A α) : take A α z = z :=
  congrArg Subtype.val (LinearMap.congr_fun (retraction A α).choose_spec ⟨z,hz⟩)

theorem take_ne (z : V) {β : I → ℕ} (hne : α ≠ β) (hz : z ∈ fiber A β) :
    take A α z = 0 := by
  have e : (exceptAt A α).mkQ z = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨β,hne,hz⟩)
  rw [take,comp_apply,comp_apply,e,map_zero,map_zero]

end LeanK6.PeriodMaps.Selection

