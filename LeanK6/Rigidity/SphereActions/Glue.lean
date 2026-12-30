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

public import LeanK6.Rigidity.SphereActions.Settle

@[expose] public section

set_option autoImplicit false

/-!
§4.2. Clutching of labelled stable spheres. It is the lift of the gluing of stable
spheres which preserves the real chamber. It carries the twists of the two parts to
the twists of the glued sphere, and it is compatible with the refinement of the tree.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Filter
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo
open scoped Classical

section Twist
variable {m r : ℕ} [NeZero r]

theorem scale_zero (c : ℂˣ) : scale c ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  rw [scale_coe,mul_zero]

variable (r) in
/-- The factor of a ratio under a twist. -/
def tip (I : Set (Fin m)) (i j k : Fin m) : ℂˣ :=
  if i ∈ I ∧ j ∈ I ∧ k ∉ I then turn r ^ (2 : ℤ) else
    if i ∈ I ∧ j ∉ I ∧ k ∈ I then (turn r ^ (2 : ℤ))⁻¹ else 1

/-- The twist multiplies the ratios by roots of unity. -/
theorem twist_val {l t : ℕ} (h : l+t ≤ m) (y : Stable m r) (i j k : Fin m) :
    (twist m l t • y).val i j k = scale (tip r (run m l t) i j k) (y.val i j k) := by
  have right : (windings m (twist m l t)).right = 1 := ordered_right (twist_pure m l t)
  change scale _ (y.val ((windings m (twist m l t)).right⁻¹ i)
    ((windings m (twist m l t)).right⁻¹ j) ((windings m (twist m l t)).right⁻¹ k)) = _
  rw [right,inv_one,Equiv.Perm.one_apply,Equiv.Perm.one_apply,Equiv.Perm.one_apply]
  by_cases hij : i = j
  · rw [hij,stable_zero,scale_zero,scale_zero]
  by_cases hik : i = k
  · rw [hik,stable_self,scale_zero,scale_zero]
  have count {i j : Fin m} (hij : i ≠ j) : total (windings m (twist m l t)).left.toAdd i j =
      if i ∈ run m l t ∧ j ∈ run m l t then 2 else 0 := by
    have hij' : i.val ≠ j.val := fun e => hij (Fin.ext e)
    rw [total,wind_twist h,wind_twist h]
    unfold block
    simp only [mem_run]
    split_ifs <;> omega
  rw [count hij,count hik]
  congr 1
  unfold tip
  by_cases a : i ∈ run m l t <;> by_cases b : j ∈ run m l t <;> by_cases c : k ∈ run m l t <;>
    simp [a,b,c]

end Twist

namespace Join
variable {t s n a r : ℕ} [NeZero r] (J : Join t s n a)

section Equivariance

/-- A twist of the outer sphere acts on the glued sphere. -/
theorem graft_twist {l c l' c' : ℕ} (h : l+c ≤ t) (h' : l'+c' ≤ n)
    (run_iff : ∀ i : Fin n, i ∈ run n l' c' ↔ J.out i ∈ run t l c)
    (y₁ : Stable t r) (y₂ : Stable s r) :
    J.graft (twist t l c • y₁) y₂ = twist n l' c' • J.graft y₁ y₂ := by
  apply Subtype.ext
  funext i j k
  rw [twist_val h']
  change J.ratio _ _ i j k = scale _ (J.ratio _ _ i j k)
  unfold ratio
  have e : tip r (run n l' c') i j k = tip r (run t l c) (J.out i) (J.out j) (J.out k) := by
    unfold tip
    simp only [run_iff]
  split_ifs with h₁ h₂ h₃
  · have one : tip r (run n l' c') i j k = 1 := by
      rw [e,J.out_same h₁.1 h₂,J.out_same h₁.2 h₂]
      unfold tip
      by_cases q : J.out j ∈ run t l c <;> simp [q]
    rw [one,scale_one]
  · rw [scale_zero]
  · rw [scale_infty]
  · rw [e,twist_val h]

/-- A twist of the inner sphere acts on the glued sphere. -/
theorem graft_twist_inner {l c l' c' : ℕ} (h : l+c ≤ s) (h' : l'+c' ≤ n)
    (run_iff : ∀ i : Fin n, i ∈ run n l' c' ↔ i ∈ run n a s ∧ J.into i ∈ run s l c)
    (y₁ : Stable t r) (y₂ : Stable s r) :
    J.graft y₁ (twist s l c • y₂) = twist n l' c' • J.graft y₁ y₂ := by
  apply Subtype.ext
  funext i j k
  rw [twist_val h']
  change J.ratio _ _ i j k = scale _ (J.ratio _ _ i j k)
  unfold ratio
  split_ifs with h₁ h₂ h₃
  · have e : tip r (run n l' c') i j k = tip r (run s l c) (J.into i) (J.into j) (J.into k) := by
      unfold tip
      simp only [run_iff,h₁.1,h₁.2,h₂,true_and]
    rw [e,twist_val h]
  · rw [scale_zero]
  · rw [scale_infty]
  · by_cases hij : i ∈ run n a s ∧ j ∈ run n a s
    · rw [J.out_same hij.1 hij.2,stable_zero,scale_zero]
    · have one : tip r (run n l' c') i j k = 1 := by
        unfold tip
        rw [ite_eq_right fun q => hij ⟨((run_iff i).mp q.1).1,((run_iff j).mp q.2.1).1⟩,
          ite_eq_right fun q => h₁ ⟨((run_iff i).mp q.1).1,((run_iff k).mp q.2.2).1⟩]
      rw [one,scale_one]

end Equivariance

section Glue

theorem exists_glue : ∃ F : Labelled t r × Labelled s r → Labelled n r, Continuous F ∧
    (∀ p, (F p).proj = J.graft p.1.proj p.2.proj) ∧
      ∀ y₁ ∈ chamber t r, ∀ y₂ ∈ chamber s r, F (lifted y₁,lifted y₂) = lifted (J.graft y₁ y₂) := by
  obtain ⟨y₁,h₁⟩ := (chamber_connected (m := t) (r := r)).nonempty
  obtain ⟨y₂,h₂⟩ := (chamber_connected (m := s) (r := r)).nonempty
  have : Nonempty (Univ t) := ⟨Univ.base t⟩
  have : Nonempty (Univ s) := ⟨Univ.base s⟩
  have cont : Continuous fun p : Labelled t r × Labelled s r => J.graft p.1.proj p.2.proj :=
    J.graft_continuous.comp (f := fun p : Labelled t r × Labelled s r => (p.1.proj,p.2.proj))
      ((Labelled.continuous_proj.comp continuous_fst).prodMk
        (Labelled.continuous_proj.comp continuous_snd))
  obtain ⟨F,hF,e,e₀⟩ := ((paving t r).prod (paving s r)).exists_lift
    (Labelled.isCoveringMap (m := n) (r := r)) cont (lifted y₁,lifted y₂)
    (lifted (J.graft y₁ y₂)) (by rw [lifted_proj,lifted_proj,lifted_proj])
  refine ⟨F,hF,e,fun x₁ k₁ x₂ k₂ => ?_⟩
  have conn : IsPreconnected (chamber t r ×ˢ chamber s r) :=
    chamber_connected.isPreconnected.prod chamber_connected.isPreconnected
  have c₁ : ContinuousOn (fun y : Stable t r × Stable s r => F (lifted y.1,lifted y.2))
      (chamber t r ×ˢ chamber s r) :=
    hF.comp_continuousOn (ContinuousOn.prodMk
      (lifted_continuousOn.comp continuousOn_fst
        fun (y : Stable t r × Stable s r) (h : y ∈ chamber t r ×ˢ chamber s r) => h.1)
      (lifted_continuousOn.comp continuousOn_snd
        fun (y : Stable t r × Stable s r) (h : y ∈ chamber t r ×ˢ chamber s r) => h.2))
  have c₂ : ContinuousOn (fun y : Stable t r × Stable s r => lifted (J.graft y.1 y.2))
      (chamber t r ×ˢ chamber s r) :=
    lifted_continuousOn.comp J.graft_continuous.continuousOn fun y h => J.graft_chamber h.1 h.2
  exact Labelled.isCoveringMap.eqOn_of_comp_eqOn conn c₁ c₂ (fun y _ => by
    change (F _).proj = (lifted _).proj
    rw [e,lifted_proj,lifted_proj,lifted_proj]) (a := (y₁,y₂)) ⟨h₁,h₂⟩ e₀ (x := (x₁,x₂)) ⟨k₁,k₂⟩

/-- Clutching of labelled stable spheres. -/
def glue (p : Labelled t r) (q : Labelled s r) : Labelled n r := J.exists_glue.choose (p,q)

theorem glue_continuous : Continuous fun p : Labelled t r × Labelled s r => J.glue p.1 p.2 :=
  J.exists_glue.choose_spec.1

theorem glue_proj (p : Labelled t r) (q : Labelled s r) :
    (J.glue p q).proj = J.graft p.proj q.proj := J.exists_glue.choose_spec.2.1 (p,q)

theorem glue_lifted {y₁ : Stable t r} {y₂ : Stable s r} (h₁ : y₁ ∈ chamber t r)
    (h₂ : y₂ ∈ chamber s r) : J.glue (lifted y₁) (lifted y₂) = lifted (J.graft y₁ y₂) :=
  J.exists_glue.choose_spec.2.2 y₁ h₁ y₂ h₂

/-- Two families of labelled spheres over the products agree if they agree at one point. -/
theorem pair_unique {F G : Labelled t r × Labelled s r → Labelled n r} (hF : Continuous F)
    (hG : Continuous G) (e : ∀ x, (F x).proj = (G x).proj) {x₀ : Labelled t r × Labelled s r}
    (e₀ : F x₀ = G x₀) : F = G := by
  have : Nonempty (Univ t) := ⟨Univ.base t⟩
  have : Nonempty (Univ s) := ⟨Univ.base s⟩
  exact ((paving t r).prod (paving s r)).lift_unique Labelled.isCoveringMap hF hG e e₀

theorem glue_twist {l c l' c' : ℕ} (h : l+c ≤ t) (h' : l'+c' ≤ n)
    (run_iff : ∀ i : Fin n, i ∈ run n l' c' ↔ J.out i ∈ run t l c)
    (p : Labelled t r) (q : Labelled s r) :
    J.glue (twist t l c • p) q = twist n l' c' • J.glue p q := by
  obtain ⟨y₁,h₁,k⟩ : ∃ y ∈ chamber t r, Collapsed y (run t l c) := by
    by_cases hc : c = 0
    · obtain ⟨y₁,h₁⟩ := (chamber_connected (m := t) (r := r)).nonempty
      refine ⟨y₁,h₁,fun i hi => ?_⟩
      rw [mem_run] at hi
      omega
    · exact exists_collapsed h (by omega)
  obtain ⟨y₂,h₂⟩ := (chamber_connected (m := s) (r := r)).nonempty
  have k' : Collapsed (J.graft y₁ y₂) (run n l' c') := by
    have := J.graft_outer k y₂
    rwa [show J.out ⁻¹' run t l c = run n l' c' from Set.ext fun i => (run_iff i).symm] at this
  have e := pair_unique (n := n)
    (F := fun x : Labelled t r × Labelled s r => J.glue (twist t l c • x.1) x.2)
    (G := fun x => twist n l' c' • J.glue x.1 x.2)
    (J.glue_continuous.comp (((continuous_const_smul _).comp continuous_fst).prodMk continuous_snd))
    ((continuous_const_smul _).comp J.glue_continuous) (fun x => by
      rw [Labelled.smul_proj,glue_proj,glue_proj,Labelled.smul_proj,J.graft_twist h h' run_iff])
    (x₀ := (lifted y₁,lifted y₂)) (by
      change J.glue (twist t l c • lifted y₁) (lifted y₂) =
        twist n l' c' • J.glue (lifted y₁) (lifted y₂)
      rw [lifted_fixed h₁ h k,J.glue_lifted h₁ h₂,lifted_fixed (J.graft_chamber h₁ h₂) h' k'])
  exact congrFun e (p,q)

theorem glue_twist_inner {l c l' c' : ℕ} (h : l+c ≤ s) (h' : l'+c' ≤ n)
    (run_iff : ∀ i : Fin n, i ∈ run n l' c' ↔ i ∈ run n a s ∧ J.into i ∈ run s l c)
    (p : Labelled t r) (q : Labelled s r) :
    J.glue p (twist s l c • q) = twist n l' c' • J.glue p q := by
  obtain ⟨y₂,h₂,k⟩ : ∃ y ∈ chamber s r, Collapsed y (run s l c) := by
    by_cases hc : c = 0
    · obtain ⟨y₁,h₁⟩ := (chamber_connected (m := s) (r := r)).nonempty
      refine ⟨y₁,h₁,fun i hi => ?_⟩
      rw [mem_run] at hi
      omega
    · exact exists_collapsed h (by omega)
  obtain ⟨y₁,h₁⟩ := (chamber_connected (m := t) (r := r)).nonempty
  have k' : Collapsed (J.graft y₁ y₂) (run n l' c') := by
    have := J.graft_inner y₁ k
    rwa [show {i | i ∈ run n a s ∧ J.into i ∈ run s l c} = run n l' c' from
      Set.ext fun i => (run_iff i).symm] at this
  have e := pair_unique (n := n)
    (F := fun x : Labelled t r × Labelled s r => J.glue x.1 (twist s l c • x.2))
    (G := fun x => twist n l' c' • J.glue x.1 x.2)
    (J.glue_continuous.comp (continuous_fst.prodMk ((continuous_const_smul _).comp continuous_snd)))
    ((continuous_const_smul _).comp J.glue_continuous) (fun x => by
      rw [Labelled.smul_proj,glue_proj,glue_proj,Labelled.smul_proj,
        J.graft_twist_inner h h' run_iff])
    (x₀ := (lifted y₁,lifted y₂)) (by
      change J.glue (lifted y₁) (twist s l c • lifted y₂) =
        twist n l' c' • J.glue (lifted y₁) (lifted y₂)
      rw [lifted_fixed h₂ h k,J.glue_lifted h₁ h₂,lifted_fixed (J.graft_chamber h₁ h₂) h' k'])
  exact congrFun e (p,q)

/-- Clutching is compatible with the fundamental groups. -/
theorem glue_act (g : Twisted t r) (k : Twisted s r) (p : Labelled t r) (q : Labelled s r) :
    J.glue (g • p) (k • q) = clutchHom r J.sum J.mark J.one (g,k) • J.glue p q := by
  have := J.sum
  have := J.mark
  have := J.one
  have outer (g : Twisted t r) : ∀ (p : Labelled t r) (q : Labelled s r), J.glue (g • p) q =
      outerHom r J.sum J.mark J.one g • J.glue p q := by
    let A : Subgroup (Twisted t r) := {
      carrier := {g | ∀ (p : Labelled t r) (q : Labelled s r), J.glue (g • p) q = outerHom r J.sum J.mark J.one g • J.glue p q}
      one_mem' := fun p q => by rw [map_one,one_smul,one_smul]
      mul_mem' := fun {a b} ha hb p q => by rw [mul_smul,ha,hb,map_mul,mul_smul]
      inv_mem' := fun {a} ha p q => by
        have := ha (a⁻¹ • p) q
        rw [smul_inv_smul] at this
        rw [this,map_inv,inv_smul_smul] }
    have le : (⊤ : Subgroup (Twisted t r)) ≤ A := by
      rw [← geo_generate,Subgroup.closure_le]
      rintro _ ⟨i,j,hij,hj,rfl⟩ p q
      rw [outer_geo J.sum J.mark J.one hij hj,Labelled.geo_smul,Labelled.geo_smul]
      refine J.glue_twist (by omega) (by unfold outerCut; split_ifs <;> omega) (fun x => ?_) p q
      have := x.isLt
      rw [mem_run,mem_run,out_val]
      unfold outerCut
      split_ifs <;> omega
    exact le (Subgroup.mem_top g)
  have inner (k : Twisted s r) : ∀ (p : Labelled t r) (q : Labelled s r), J.glue p (k • q) =
      innerHom r J.sum J.mark k • J.glue p q := by
    let A : Subgroup (Twisted s r) := {
      carrier := {k | ∀ (p : Labelled t r) (q : Labelled s r), J.glue p (k • q) = innerHom r J.sum J.mark k • J.glue p q}
      one_mem' := fun p q => by rw [map_one,one_smul,one_smul]
      mul_mem' := fun {a b} ha hb p q => by rw [mul_smul,ha,hb,map_mul,mul_smul]
      inv_mem' := fun {a} ha p q => by
        have := ha p (a⁻¹ • q)
        rw [smul_inv_smul] at this
        rw [this,map_inv,inv_smul_smul] }
    have le : (⊤ : Subgroup (Twisted s r)) ≤ A := by
      rw [← geo_generate,Subgroup.closure_le]
      rintro _ ⟨i,j,hij,hj,rfl⟩ p q
      rw [inner_geo J.sum J.mark hij hj,Labelled.geo_smul,Labelled.geo_smul]
      refine J.glue_twist_inner (by omega) (by omega) (fun x => ?_) p q
      have := x.isLt
      rw [mem_run,mem_run,mem_run,into_val]
      split_ifs <;> omega
    exact le (Subgroup.mem_top k)
  rw [outer,inner,clutchHom_mk,mul_smul]

end Glue
end Join

end LeanK6.PeriodMaps.Spheres
end
