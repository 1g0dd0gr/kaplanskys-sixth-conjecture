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

public import Mathlib.Tactic.LinearCombination
public import LeanK6.Rigidity.Cohomology.Sphere.FramedSpherical
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.PoleMotion
open scoped BigOperators Classical

variable {I : Type} [Fintype I]

def bump (r : ℝ) (a z : ℂ) : ℝ := max 0 (1-dist z a/r)

def tick (r : ℝ) (a b : I → ℂ) (z : ℂ) : ℂ :=
  z + ∑ i, bump r (a i) z • (b i-a i)

theorem tick_cont (r : ℝ) : Continuous (fun w : (I → ℂ) × (I → ℂ) × ℂ =>
    tick r w.1 w.2.1 w.2.2) := by
  unfold tick bump
  fun_prop

theorem tick_diag (r : ℝ) (a : I → ℂ) (z : ℂ) : tick r a a z = z := by
  simp [tick]

theorem tick_mark (r : ℝ) (hr : 0<r) (a b : I → ℂ)
    (sep : ∀i j, i ≠ j → r ≤ dist (a i) (a j)) (i : I) : tick r a b (a i) = b i := by
  unfold tick
  rw [Finset.sum_eq_single i]
  · simp [bump]
  · intro j _ ne
    have p : 1 ≤ dist (a i) (a j) / r := (le_div_iff₀ hr).mpr (by simpa using! sep i j ne.symm)
    rw [bump,max_eq_left (sub_nonpos.mpr p),zero_smul]
  · simp

theorem bump_dist (r : ℝ) (hr : 0<r) (a x y : ℂ) :
    |bump r a x - bump r a y| ≤ dist x y / r := by
  have hx := dist_triangle x y a
  have hy := dist_triangle y x a
  rw [dist_comm y x] at hy
  have dx : dist x a / r ≤ dist y a / r + dist x y / r := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hr.le
    linarith
  have dy : dist y a / r ≤ dist x a / r + dist x y / r := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by simpa [add_comm] using! hy) hr.le
  have nn : 0 ≤ dist x y / r := div_nonneg dist_nonneg hr.le
  unfold bump
  rw [abs_le, max_def, max_def]
  split <;> split <;> constructor <;> linarith

theorem tick_injective (r : ℝ) (hr : 0<r) (a b : I → ℂ)
    (small : ∀i, ‖b i-a i‖ ≤ r / (2*((Fintype.card I:ℝ)+1))) :
    Function.Injective (tick r a b) := by
  intro x y e
  let u (z : ℂ) (i : I) := bump r (a i) z • (b i-a i)
  have eq : x-y = ∑ i, (u y i - u x i) := by
    change x + ∑i,u x i = y + ∑i,u y i at e
    rw [Finset.sum_sub_distrib]
    linear_combination e
  have p (i : I) : ‖u y i-u x i‖ ≤ (dist x y/r) * (r/(2*((Fintype.card I:ℝ)+1))) := by
    dsimp only [u]
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (by simpa [abs_sub_comm] using! bump_dist r hr (a i) x y) (small i)
      (norm_nonneg _) (div_nonneg dist_nonneg hr.le)
  have h := (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => p i))
  rw [←eq, ←dist_eq_norm] at h
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  have hn : 0 ≤ (Fintype.card I:ℝ) := Nat.cast_nonneg _
  have hs : 0 < r * (2*((Fintype.card I:ℝ)+1)) := by positivity
  have rt : (Fintype.card I:ℝ) * (dist x y / r * (r / (2*((Fintype.card I:ℝ)+1)))) =
    ((Fintype.card I:ℝ) * dist x y) / (2*((Fintype.card I:ℝ)+1)) := by
    field_simp [hr.ne']
  rw [rt,le_div_iff₀ (by positivity)] at h
  have : dist x y = 0 := le_antisymm (by nlinarith [mul_nonneg hn (dist_nonneg (x:=x) (y:=y))]) dist_nonneg
  exact dist_eq_zero.mp this

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.PoleMotion



noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.PoleMotion
open scoped Classical
open Set
variable {I : Type} [Fintype I]

private theorem uniform_floor {A : Type} [Finite A] (P : A → ℝ → Prop)
    (down : ∀i ⦃r s⦄, 0<s → s≤r → P i r → P i s)
    (one : ∀i, ∃r:ℝ,0<r ∧ P i r) : ∃r:ℝ,0<r ∧ ∀i,P i r := by
  letI := Fintype.ofFinite A
  suffices h : ∀ s : Finset A, ∃r:ℝ,0<r ∧ ∀i∈s,P i r by
    simpa using! h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨r,hr,h⟩ := ih
    obtain ⟨t,ht,hi⟩ := one i
    have hp : 0<min r t := lt_min hr ht
    refine ⟨min r t,hp,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with e | hs
    · subst j
      exact down i hp (min_le_right _ _) hi
    · exact down j hp (min_le_left _ _) (h j hs)

section Uniform
variable {Y : Type} [PseudoMetricSpace Y] [CompactSpace Y]

theorem uniform_separation [Nonempty Y] (a : Y → I → ℂ) (co : Continuous a)
    (inj : ∀ y, Function.Injective (a y)) :
    ∃ r : ℝ, 0<r ∧ ∀ y i j, i ≠ j → r ≤ dist (a y i) (a y j) := by
  let P (ij : I × I) (r : ℝ) := ∀y,ij.1 ≠ ij.2 → r ≤ dist (a y ij.1) (a y ij.2)
  have aux (ij : I × I) : ∃r:ℝ,0<r ∧ P ij r := by
    by_cases e : ij.1 = ij.2
    · exact ⟨1,zero_lt_one,fun _ h => (h e).elim⟩
    · have cc : Continuous (fun y => dist (a y ij.1) (a y ij.2)) :=
        ((continuous_apply _).comp co).dist ((continuous_apply _).comp co)
      obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty cc.continuousOn
      exact ⟨_,dist_pos.mpr (fun h => e (inj y h)),fun z _ => hy (mem_univ z)⟩
  obtain ⟨r,h,hr⟩ := uniform_floor P (fun _ _ _ _ l p _ e => l.trans (p _ e)) aux
  exact ⟨r,h,fun y i j e => hr (i,j) y e⟩

theorem uniform_step (a : Y → I → ℂ) (co : Continuous a) {ε : ℝ} (h : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ ∀ x y, dist x y < δ → ∀ i, ‖(a y i)-(a x i)‖ ≤ ε := by
  let P (i:I) (δ:ℝ) := ∀ x y,dist x y < δ → ‖(a y i)-(a x i)‖ ≤ ε
  have aux (i:I) : ∃δ:ℝ,0<δ ∧ P i δ := by
    obtain ⟨δ,hd,W⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous ((continuous_apply i).comp co)) ε h
    exact ⟨δ,hd,fun x y e => by
      rw [←dist_eq_norm,dist_comm]; exact (W e).le⟩
  obtain ⟨δ,hd,U⟩ := uniform_floor P (fun _ _ _ _ l p x y e => p x y (e.trans_le l)) aux
  exact ⟨δ,hd,fun x y e i => U i x y e⟩
end Uniform

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.PoleMotion

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.PoleMotion
open scoped Classical
open Set
variable {I : Type} [Fintype I]

def mesh (N j : ℕ) (t : unitInterval) : unitInterval :=
  ⟨(t.val * (min j N : ℕ)) / (N:ℝ), by
    constructor
    · exact div_nonneg (mul_nonneg t.property.1 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    · by_cases h : N = 0
      · simp [h]
      · rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero h)]
        have a : ((min j N : ℕ):ℝ) ≤ (N:ℝ) := by exact_mod_cast min_le_right j N
        calc t.val * (min j N : ℕ) ≤ 1 * (N:ℝ) := by gcongr; exact t.property.2
             _ = _ := rfl⟩

theorem mesh_cont (N j : ℕ) : Continuous (mesh N j) :=
  ((continuous_subtypeVal.mul continuous_const).div_const _).subtype_mk _

theorem mesh_zero (N : ℕ) (t : unitInterval) : mesh N 0 t = 0 := by
  apply Subtype.ext
  simp [mesh]

theorem mesh_at_zero (N j : ℕ) : mesh N j 0 = 0 := by
  apply Subtype.ext
  simp [mesh]

theorem mesh_end {N : ℕ} (h : 0<N) (t : unitInterval) : mesh N N t = t := by
  apply Subtype.ext
  change t.val * (min N N : ℕ) / (N:ℝ) = t.val
  rw [min_self,mul_div_cancel_right₀ _ (by exact_mod_cast h.ne')]

theorem mesh_step {N j : ℕ} (h : j<N) (t : unitInterval) :
    dist (mesh N j t) (mesh N (j+1) t) ≤ (1:ℝ)/N := by
  have pos : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt h
  rw [Subtype.dist_eq,Real.dist_eq]
  change |(t.val * (min j N : ℕ))/(N:ℝ) - (t.val * (min (j+1) N : ℕ))/(N:ℝ)| ≤ _
  rw [min_eq_left h.le,min_eq_left (Nat.succ_le_of_lt h),Nat.cast_succ,←sub_div]
  rw [show t.val*(j:ℝ)-t.val*((j:ℝ)+1) = -t.val by ring,abs_div,abs_neg,
      abs_of_nonneg t.property.1,abs_of_pos pos]
  exact div_le_div_of_nonneg_right t.property.2 pos.le

section
variable {Y : Type} [PseudoMetricSpace Y] [CompactSpace Y] [Nonempty Y]
  (a : unitInterval × Y → I → ℂ) (p : Y → ℂ)

def walk (r : ℝ) (N : ℕ) : ℕ → unitInterval × Y → ℂ
  | 0 => fun x => p x.2
  | j+1 => fun x => tick r (a (mesh N j x.1,x.2)) (a (mesh N (j+1) x.1,x.2))
      (walk r N j x)

theorem walk_cont (r : ℝ) (N j : ℕ) (co : Continuous a) (cp : Continuous p) :
    Continuous (walk a p r N j) := by
  induction j with
  | zero => exact cp.comp continuous_snd
  | succ j ih =>
    let d (k : ℕ) := co.comp (((mesh_cont N k).comp continuous_fst).prodMk continuous_snd)
    exact (tick_cont r).comp ((d j).prodMk ((d (j+1)).prodMk ih))

theorem walk_avoids (r : ℝ) (N j : ℕ) (hr : 0<r) (hj : j≤N)
    (sep : ∀x i k, i≠k → r≤dist (a x i) (a x k))
    (near : ∀ (x : unitInterval × Y) j, j<N → ∀i, ‖a (mesh N (j+1) x.1,x.2) i-a (mesh N j x.1,x.2) i‖
      ≤ r/(2*((Fintype.card I:ℝ)+1)))
    (hp : ∀ y i, p y ≠ a (0,y) i)
    (x : unitInterval × Y) (i : I) : walk a p r N j x ≠ a (mesh N j x.1,x.2) i := by
  induction j with
  | zero => simpa [walk,mesh_zero] using! hp x.2 i
  | succ j ih =>
    have lt : j < N := hj
    intro e
    have w := tick_mark r hr (a (mesh N j x.1,x.2)) (a (mesh N (j+1) x.1,x.2)) (sep _) i
    exact ih lt.le ((tick_injective r hr _ _ (near x j lt)) (e.trans w.symm))

theorem walk_constant (r : ℝ) (N j : ℕ) (x : unitInterval × Y)
    (constant : ∀ t : unitInterval, a (t,x.2)=a (0,x.2)) : walk a p r N j x = p x.2 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [walk]; rw [constant (mesh N j x.1),constant (mesh N (j+1) x.1),tick_diag,ih]

theorem walk_start (r : ℝ) (N j : ℕ) (y : Y) : walk a p r N j (0,y) = p y := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [walk,mesh_at_zero,tick_diag,ih]

theorem carry (co : Continuous a) (cp : Continuous p) (inj : ∀ x, Function.Injective (a x))
    (hp : ∀ y i, p y ≠ a (0,y) i) :
    ∃ q : C(unitInterval × Y, ℂ),
      (∀ x i, q x ≠ a x i) ∧ (∀ y, q (0,y) = p y) ∧
      ∀ x, (∀ t : unitInterval, a (t,x.2)=a (0,x.2)) → q x=p x.2 := by
  obtain ⟨r,hr,sep⟩ := uniform_separation a co inj
  have pos : 0 < r/(2*((Fintype.card I:ℝ)+1)) := by positivity
  obtain ⟨δ,hδ,uδ⟩ := uniform_step a co pos
  obtain ⟨N,hN⟩ := exists_nat_gt δ⁻¹
  have np : 0<(N:ℝ) := (inv_pos.mpr hδ).trans hN
  have nn : 0<N := by exact_mod_cast np
  have small : (1:ℝ)/(N:ℝ) < δ := by
    rw [div_lt_iff₀ np]
    have l := (div_lt_iff₀ hδ).mp (show (1:ℝ)/δ < (N:ℝ) by rwa [one_div])
    simpa [mul_comm] using! l
  have near (x : unitInterval × Y) (j : ℕ) (hj : j<N) :=
    uδ (mesh N j x.1,x.2) (mesh N (j+1) x.1,x.2)
      (by rw [dist_prod_same_right]; exact (mesh_step hj x.1).trans_lt small)
  refine ⟨⟨walk a p r N N,walk_cont a p r N N co cp⟩,?_,walk_start a p r N N,walk_constant a p r N N⟩
  intro x i
  simpa only [mesh_end nn] using! walk_avoids a p r N N hr le_rfl sep near hp x i
end
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.PoleMotion
