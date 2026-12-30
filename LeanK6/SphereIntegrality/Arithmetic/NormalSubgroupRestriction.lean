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

public import LeanK6.SphereIntegrality.Arithmetic.OrbitSpan

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
The socle argument gives semisimplicity of the geometric restriction of an irreducible
finite-dimensional arithmetic representation.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

namespace NormalSubgroupRestriction
open Module Constituent Constituent.Extension
variable {V G : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [Group G]

def Stable (ρ : G →* End ℂ V) (U : Submodule ℂ V) := ∀ g x, x ∈ U → ρ g x ∈ U

theorem extrema (P : Submodule ℂ V → Prop) (h : ∃ W, P W) :
    (∃ W, P W ∧ ∀ U, P U → finrank ℂ W ≤ finrank ℂ U) ∧
    (∃ W, P W ∧ ∀ U, P U → finrank ℂ U ≤ finrank ℂ W) := by
  classical
  have small (f : Submodule ℂ V → ℕ) : ∃ W, P W ∧ ∀ U, P U → f W ≤ f U := by
    have e : ∃ n : ℕ, ∃ W, P W ∧ f W = n := by
      obtain ⟨W,hw⟩ := h
      exact ⟨_,W,hw,rfl⟩
    obtain ⟨W,hw,fW⟩ := Nat.find_spec e
    refine ⟨W,hw,fun U hu => ?_⟩
    rw [fW]
    exact Nat.find_min' e ⟨U,hu,rfl⟩
  refine ⟨small (fun W => finrank ℂ W),?_⟩
  obtain ⟨W,hw,least⟩ := small (fun W => finrank ℂ V - finrank ℂ W)
  refine ⟨W,hw,fun U hu => ?_⟩
  have le : finrank ℂ V - finrank ℂ W ≤ finrank ℂ V - finrank ℂ U := least U hu
  have hb := U.finrank_le
  have hc := W.finrank_le
  omega

omit [FiniteDimensional ℂ V] in
theorem sup_stable (ρ : G →* End ℂ V) (W U : Submodule ℂ V)
    (hw : Stable ρ W) (hu : Stable ρ U) : Stable ρ (W ⊔ U) := by
  intro g x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨_,hw g a ha,_,hu g b hb,(map_add _ _ _).symm⟩

variable (ρ : G →* End ℂ V) (H : Subgroup G) [hn : H.Normal]
  (M U : Submodule ℂ V)

omit [FiniteDimensional ℂ V] in
theorem translate (g : G) (h : Stable (ρ.comp H.subtype) M) :
    Stable (ρ.comp H.subtype) (M.map (ρ g)) := by
  rintro x _ ⟨v,hv,rfl⟩
  let y : H := ⟨g⁻¹ * x.val * (g⁻¹)⁻¹,hn.conj_mem _ x.property g⁻¹⟩
  refine ⟨_,h y v hv,?_⟩
  change ρ g (ρ (g⁻¹ * x.val * (g⁻¹)⁻¹) v) = ρ x.val (ρ g v)
  rw [← End.mul_apply,← End.mul_apply,← map_mul,← map_mul,inv_inv,← mul_assoc,
    ← mul_assoc,mul_inv_cancel,one_mul]

omit [FiniteDimensional ℂ V] in
theorem translate_back (g : G) (h : Stable (ρ.comp H.subtype) U) :
    Stable (ρ.comp H.subtype) (U.comap (ρ g)) := by
  intro x v hv
  let y : H := ⟨g * x.val * g⁻¹,hn.conj_mem _ x.property g⟩
  have e := h y (ρ g v) hv
  change ρ (g * x.val * g⁻¹) (ρ g v) ∈ U at e
  change ρ g (ρ x.val v) ∈ U
  rw [← End.mul_apply,← map_mul,inv_mul_cancel_right] at e
  rwa [← End.mul_apply,← map_mul]

theorem simple_disjoint (g : G)
    (hM : Stable (ρ.comp H.subtype) M) (hU : Stable (ρ.comp H.subtype) U)
    (simple : ∀ T, Stable (ρ.comp H.subtype) T ∧ T ≠ ⊥ → finrank ℂ M ≤ finrank ℂ T)
    (n : ¬ M.map (ρ g) ≤ U) :
    Disjoint U (M.map (ρ g)) := by
  let T := M ⊓ U.comap (ρ g)
  have le : T < M := lt_of_le_of_ne inf_le_left (by
    intro h
    apply n
    have z : T ≤ U.comap (ρ g) := inf_le_right
    rw [h] at z
    exact Submodule.map_le_iff_le_comap.mpr z)
  have z : T = ⊥ := by
    by_contra ne
    have st : Stable (ρ.comp H.subtype) T := fun x v h =>
      ⟨hM x v h.1,translate_back ρ H U g hU x v h.2⟩
    exact (Submodule.finrank_lt_finrank_of_lt le).not_ge (simple T ⟨st,ne⟩)
  apply Submodule.disjoint_def.mpr
  rintro _ hy ⟨v,hv,rfl⟩
  have ht : v ∈ T := ⟨hv,hy⟩
  rw [z,Submodule.mem_bot] at ht
  rw [ht,map_zero]

omit [FiniteDimensional ℂ V] in
theorem disjoint_sup (W U T : Submodule ℂ V) (h : Disjoint W U)
    (k : Disjoint (W ⊔ U) T) : Disjoint W (U ⊔ T) := by
  apply Submodule.disjoint_def.mpr
  intro x hx hu
  obtain ⟨u,hU,t,ht,rfl⟩ := Submodule.mem_sup.mp hu
  have a : u+t ∈ W ⊔ U := (show W ≤ W ⊔ U from le_sup_left) hx
  have b : u ∈ W ⊔ U := (show U ≤ W ⊔ U from le_sup_right) hU
  have c : t ∈ W ⊔ U := by simpa using (W ⊔ U).sub_mem a b
  have et := Submodule.disjoint_def.mp k t c ht
  rw [et,add_zero] at hx ⊢
  exact Submodule.disjoint_def.mp h u hx hU

theorem restrict [Nontrivial V] (i : Irreducible ρ) :
    (ordinary (ρ.comp H.subtype)).SplitAction := by
  intro W hw
  let T := ρ.comp H.subtype
  have hex : ∃ X, Stable T X ∧ X ≠ ⊥ :=
    ⟨⊤,fun _ _ _ => Submodule.mem_top,top_ne_bot⟩
  obtain ⟨M,⟨hM,nM⟩,mn⟩ := (extrema _ hex).1
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nM
  have hex' : ∃ X, Stable T X ∧ Disjoint W X :=
    ⟨⊥,by intro g x hx; rw [Submodule.mem_bot] at hx; rw [hx,map_zero]; exact Submodule.zero_mem _,
      disjoint_bot_right⟩
  obtain ⟨U,⟨hu,du⟩,mx⟩ := (extrema _ hex').2
  refine ⟨U,⟨du,?_⟩,hu⟩
  apply codisjoint_iff.mpr
  by_contra ne
  obtain ⟨g,ng⟩ : ∃ g : G, ¬ M.map (ρ g) ≤ W ⊔ U := by
    by_contra! h
    apply ne
    apply top_unique
    rw [← orbit_span ρ i v nv]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact h g ⟨v,hv,rfl⟩
  have d := simple_disjoint ρ H M (W ⊔ U) g hM (sup_stable T W U hw hu) mn ng
  have le : U < U ⊔ M.map (ρ g) := lt_of_le_of_ne le_sup_left (by
    intro e
    apply ng
    have h : M.map (ρ g) ≤ U := by
      have hd : M.map (ρ g) ≤ U ⊔ M.map (ρ g) := le_sup_right
      rwa [← e] at hd
    exact h.trans le_sup_right)
  exact (Submodule.finrank_lt_finrank_of_lt le).not_ge
    (mx _ ⟨sup_stable T _ _ hu (translate ρ H M g hM),disjoint_sup W U _ du d⟩)

end NormalSubgroupRestriction
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
