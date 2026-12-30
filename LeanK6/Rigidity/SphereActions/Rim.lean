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

public import LeanK6.Rigidity.SphereActions.Refine
public import LeanK6.ColoredSpheres.Cabling.Rotation

@[expose] public section

set_option autoImplicit false

/-! §4.2. The sphere with two marks in the disk and one outer mark has no
moduli. On the four-pointed sphere with the marks 0, x, 1 and infinity the
marking rotation is the map x ↦ 1-x followed by the relabelling of the
marks: it exchanges the roots of x and of 1-x. It preserves the real
chamber 0 ≤ x ≤ 1 and reverses it. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Filter
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo
open scoped Classical

section Few
variable {r : ℕ} [NeZero r]

instance : Subsingleton (Stable 2 r) := ⟨fun y z => by
  apply Subtype.ext
  funext i j k
  by_cases hij : i = j
  · rw [hij,stable_zero,stable_zero]
  by_cases hik : i = k
  · rw [hik,stable_self,stable_self]
  have e : j = k := Fin.ext (by
    have a : i.val ≠ j.val := fun q => hij (Fin.ext q)
    have b : i.val ≠ k.val := fun q => hik (Fin.ext q)
    omega)
  subst e
  have one (y : Stable 2 r) : y.val i j j = ((1 : ℂ) : OnePoint ℂ) := stable_eq fun u => by
    change ((_ / _ : ℂ) : OnePoint ℂ) = _
    rw [div_self (u.ne i j hij)]
  rw [one,one]⟩

/-- The three-pointed sphere. -/
instance : Subsingleton (Labelled 2 r) := ⟨fun p q =>
  Labelled.isCoveringMap.constOn_of_comp isPreconnected_univ continuousOn_id
    (fun _ _ _ _ => Subsingleton.elim _ _) (Set.mem_univ p) (Set.mem_univ q)⟩

end Few

section Mirror
variable {m r : ℕ} [NeZero r]

/-- The marks in the opposite order, after the map z ↦ -z. -/
def Roots.flip (u : Roots m r) : Roots m r where
  w i j := u.w i.rev j.rev
  symm i j := u.symm _ _
  diag i := u.diag _
  ne i j h := u.ne _ _ fun e => h (Fin.rev_injective e)
  add i k j h₁ h₂ := by
    have h := u.add j.rev k.rev i.rev (Fin.rev_le_rev.mpr h₂) (Fin.rev_le_rev.mpr h₁)
    rw [u.symm i.rev k.rev,u.symm k.rev j.rev,u.symm i.rev j.rev,← h,add_comm]

theorem Positive.flip {u : Roots m r} (h : Positive u) : Positive u.flip := by
  intro i j hij
  change 0 < (u.w i.rev j.rev).re ∧ (u.w i.rev j.rev).im = 0
  rw [u.symm]
  exact h _ _ (Fin.rev_lt_rev.mpr hij)

/-- The marks of a stable sphere in the opposite order. -/
def mirror (y : Stable m r) : Stable m r := ⟨fun i j k => y.val i.rev j.rev k.rev,by
  have c : Continuous fun (y : Ratios m) (i j k : Fin m) => y i.rev j.rev k.rev := by fun_prop
  refine map_mem_closure c y.property ?_
  rintro _ ⟨u,rfl⟩
  exact ⟨u.flip,rfl⟩⟩

theorem mirror_continuous : Continuous (mirror (m := m) (r := r)) :=
  Continuous.subtype_mk (continuous_pi fun (i : Fin m) => continuous_pi fun (j : Fin m) =>
    continuous_pi fun (k : Fin m) => coord_continuous i.rev j.rev k.rev) _

theorem mirror_open (u : Roots m r) : mirror u.toStable = u.flip.toStable := rfl

theorem mirror_mirror (y : Stable m r) : mirror (mirror y) = y := by
  apply Subtype.ext
  funext i j k
  change y.val i.rev.rev j.rev.rev k.rev.rev = _
  rw [Fin.rev_rev,Fin.rev_rev,Fin.rev_rev]

theorem mirror_chamber {y : Stable m r} (h : y ∈ chamber m r) : mirror y ∈ chamber m r := by
  refine map_mem_closure mirror_continuous h ?_
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨u.flip,hu.flip,rfl⟩

theorem mirror_collapsed {y : Stable m r} {I : Set (Fin m)} (h : Collapsed y I) :
    Collapsed (mirror y) (Fin.rev ⁻¹' I) := fun i hi j hj k hk =>
  h _ hi _ hj _ hk

theorem mirror_twist {l t l' : ℕ} (h : l+t ≤ m) (h' : l'+t ≤ m)
    (run_iff : ∀ i : Fin m, i ∈ run m l' t ↔ i.rev ∈ run m l t) (y : Stable m r) :
    mirror (twist m l t • y) = twist m l' t • mirror y := by
  apply Subtype.ext
  funext i j k
  rw [twist_val h']
  change (twist m l t • y).val i.rev j.rev k.rev = scale _ (y.val i.rev j.rev k.rev)
  rw [twist_val h]
  congr 2
  unfold tip
  simp only [run_iff]

/-- The twists about one mark and about all marks do not move the stable spheres. -/
theorem twist_trivial {l t : ℕ} (h : l+t ≤ m) (ht : t ≤ 1 ∨ t = m) (y : Stable m r) :
    twist m l t • y = y := by
  apply Subtype.ext
  funext i j k
  rw [twist_val h]
  by_cases hij : i = j
  · rw [hij,stable_zero,scale_zero]
  by_cases hik : i = k
  · rw [hik,stable_self,scale_zero]
  have one : tip r (run m l t) i j k = 1 := by
    have a : i.val ≠ j.val := fun q => hij (Fin.ext q)
    have b : i.val ≠ k.val := fun q => hik (Fin.ext q)
    have := j.isLt
    have := k.isLt
    unfold tip
    simp only [mem_run]
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  rw [one,scale_one]

theorem mirror_graft {t s n a a' : ℕ} (J : Join t s n a) (J' : Join t s n a')
    (e : a+a'+1 = t) (y₁ : Stable t r) (y₂ : Stable s r) :
    mirror (J.graft y₁ y₂) = J'.graft (mirror y₁) (mirror y₂) := by
  have := J.sum
  have := J.one
  have key (i : Fin n) : (i.rev ∈ run n a s ↔ i ∈ run n a' s) ∧ J.out i.rev = (J'.out i).rev ∧
      (i ∈ run n a' s → J.into i.rev = (J'.into i).rev) := by
    have := i.isLt
    simp only [mem_run,Fin.ext_iff,Join.out_val,Join.into_val,Fin.val_rev]
    refine ⟨?_,?_,?_⟩
    · omega
    · split_ifs <;> omega
    · intro h
      split_ifs <;> omega
  apply Subtype.ext
  funext i j k
  obtain ⟨i₁,i₂,i₃⟩ := key i
  obtain ⟨j₁,j₂,j₃⟩ := key j
  obtain ⟨k₁,k₂,k₃⟩ := key k
  change J.ratio y₁.val y₂.val i.rev j.rev k.rev = J'.ratio (mirror y₁).val (mirror y₂).val i j k
  unfold Join.ratio
  simp only [i₁,j₁,k₁,i₂,j₂,k₂,Fin.rev_inj]
  split_ifs with h₁ h₂ h₃
  · rw [i₃ h₁.1,j₃ h₂,k₃ h₁.2]
    rfl
  · rfl
  · rfl
  · rfl

theorem exists_turnover : ∃ F : Labelled m r → Labelled m r, Continuous F ∧
    (∀ p, (F p).proj = mirror p.proj) ∧ ∀ y ∈ chamber m r, F (lifted y) = lifted (mirror y) := by
  obtain ⟨y₀,h₀⟩ := (chamber_connected (m := m) (r := r)).nonempty
  obtain ⟨F,hF,e,e₀⟩ := (paving m r).exists_lift (Labelled.isCoveringMap (m := m) (r := r))
    (mirror_continuous.comp Labelled.continuous_proj) (lifted y₀) (lifted (mirror y₀))
    (by rw [Function.comp_apply,lifted_proj,lifted_proj])
  refine ⟨F,hF,e,fun y hy => ?_⟩
  exact Labelled.isCoveringMap.eqOn_of_comp_eqOn chamber_connected.isPreconnected
    (hF.comp_continuousOn lifted_continuousOn)
    (lifted_continuousOn.comp mirror_continuous.continuousOn fun _ h => mirror_chamber h)
    (fun y _ => by
      change (F _).proj = (lifted _).proj
      rw [e,Function.comp_apply,lifted_proj,lifted_proj]) h₀ e₀ hy

/-- The marks of the labelled spheres in the opposite order. -/
def turnover (p : Labelled m r) : Labelled m r := exists_turnover.choose p

theorem turnover_continuous : Continuous (turnover (m := m) (r := r)) :=
  exists_turnover.choose_spec.1

theorem turnover_proj (p : Labelled m r) : (turnover p).proj = mirror p.proj :=
  exists_turnover.choose_spec.2.1 p

theorem turnover_lifted {y : Stable m r} (h : y ∈ chamber m r) :
    turnover (lifted y) = lifted (mirror y) := exists_turnover.choose_spec.2.2 y h

/-- A twist of which the image is known at one point of the chamber. -/
theorem turnover_twist {l t l' t' : ℕ} (h : l+t ≤ m) (h' : l'+t' ≤ m)
    (all : ∀ y : Stable m r, mirror (twist m l t • y) = twist m l' t' • mirror y)
    (ex : ∃ y ∈ chamber m r, Collapsed y (run m l t) ∧ Collapsed (mirror y) (run m l' t'))
    (p : Labelled m r) : turnover (twist m l t • p) = twist m l' t' • turnover p := by
  obtain ⟨y,hy,k,k'⟩ := ex
  have e := (paving m r).lift_unique (Labelled.isCoveringMap (m := m) (r := r))
    (turnover_continuous.comp (continuous_const_smul (twist m l t)))
    ((continuous_const_smul (twist m l' t')).comp turnover_continuous) (fun p => by
      change (turnover (twist m l t • p)).proj = (twist m l' t' • turnover p).proj
      rw [Labelled.smul_proj,turnover_proj,turnover_proj,Labelled.smul_proj,all])
    (x₀ := lifted y) (by
      change turnover (twist m l t • lifted y) = twist m l' t' • turnover (lifted y)
      rw [lifted_fixed hy h k,turnover_lifted hy,lifted_fixed (mirror_chamber hy) h' k'])
  exact congrFun e p

end Mirror

section Four
variable {r : ℕ} [NeZero r]

theorem collapsed_single {m l : ℕ} (y : Stable m r) : Collapsed y (run m l 1) := by
  intro i hi j hj k _
  have e : i = j := Fin.ext (by rw [mem_run] at hi hj; omega)
  rw [e]
  exact stable_zero y j k

theorem collapsed_all {m : ℕ} (y : Stable m r) : Collapsed y (run m 0 m) :=
  fun _ _ _ _ k hk => absurd (show k ∈ run m 0 m from ⟨Nat.zero_le _,by have := k.isLt; omega⟩) hk

/-- The marking rotation of the four-pointed sphere. -/
theorem turnover_act (g : Twisted 3 r) (p : Labelled 3 r) :
    turnover (g • p) = turnFour r g • turnover p := by
  let A : Subgroup (Twisted 3 r) := {
    carrier := {g | ∀ p : Labelled 3 r, turnover (g • p) = turnFour r g • turnover p}
    one_mem' := fun p => by rw [map_one,one_smul,one_smul]
    mul_mem' := fun {a b} ha hb p => by rw [mul_smul,ha,hb,map_mul,mul_smul]
    inv_mem' := fun {a} ha p => by
      have := ha (a⁻¹ • p)
      rw [smul_inv_smul] at this
      rw [this,map_inv,inv_smul_smul] }
  -- the twists which act trivially on the stable spheres
  have small {l t l' t' : ℕ} (h : l+t ≤ 3) (h' : l'+t' ≤ 3) (ht : t ≤ 1 ∨ t = 3)
      (ht' : t' ≤ 1 ∨ t' = 3) (k : ∀ y : Stable 3 r, Collapsed y (run 3 l t))
      (k' : ∀ y : Stable 3 r, Collapsed y (run 3 l' t')) (p : Labelled 3 r) :
      turnover (twist 3 l t • p) = twist 3 l' t' • turnover p := by
    obtain ⟨y,hy⟩ := (chamber_connected (m := 3) (r := r)).nonempty
    exact turnover_twist h h' (fun y => by rw [twist_trivial h ht,twist_trivial h' ht'])
      ⟨y,hy,k _,k' _⟩ p
  -- the twists about two marks
  have pair {l l' : ℕ} (e : l+l' = 1) (p : Labelled 3 r) :
      turnover (twist 3 l 2 • p) = twist 3 l' 2 • turnover p := by
    have run_iff : ∀ i : Fin 3, i ∈ run 3 l' 2 ↔ i.rev ∈ run 3 l 2 := by
      intro i
      have := i.isLt
      rw [mem_run,mem_run,Fin.val_rev]
      omega
    obtain ⟨y,hy,k⟩ := exists_collapsed (r := r) (show l+2 ≤ 3 by omega) (by omega)
    refine turnover_twist (by omega) (by omega) (mirror_twist (by omega) (by omega) run_iff)
      ⟨y,hy,k,?_⟩ p
    have := mirror_collapsed k
    rwa [show Fin.rev ⁻¹' run 3 l 2 = run 3 l' 2 from Set.ext fun i => (run_iff i).symm] at this
  have le : (⊤ : Subgroup (Twisted 3 r)) ≤ A := by
    rw [← geo_generate,Subgroup.closure_le]
    rintro _ ⟨a,b,hab,hb,rfl⟩ p
    have cases : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 0 ∧ b = 3) ∨
        (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3) := by omega
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [turn_first]
      exact small (by omega) (by omega) (by omega) (by omega) collapsed_single collapsed_all p
    · rw [turn_second]
      exact small (by omega) (by omega) (by omega) (by omega) collapsed_single collapsed_single p
    · rw [turn_third]
      exact small (by omega) (by omega) (by omega) (by omega) collapsed_single collapsed_single p
    · rw [turn_outer]
      exact small (by omega) (by omega) (by omega) (by omega) collapsed_all collapsed_single p
    · rw [turn_left]
      exact pair (by omega) p
    · rw [turn_right]
      exact pair (by omega) p
  exact le (Subgroup.mem_top g) p

/-- The marks 0 < x < 1. -/
def three (x : ℝ) (h : 0 < x ∧ x < 1) : {x : Fin 3 → ℝ // StrictMono x} :=
  ⟨![0,x,1],by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    · exact h.1
    · exact h.2⟩

theorem three_flip {x : ℝ} (h : 0 < x ∧ x < 1) (h' : 0 < 1-x ∧ 1-x < 1) :
    (realRoots r (three x h)).flip = realRoots r (three (1-x) h') := by
  have e (i : Fin 3) : (three x h).val i.rev = 1 - (three (1-x) h').val i := by
    fin_cases i
    · change (1 : ℝ) = 1-0
      ring
    · change x = 1-(1-x)
      ring
    · change (0 : ℝ) = 1-1
      ring
  refine Roots.ext fun i j => ?_
  change (realRoots r (three x h)).w i.rev j.rev = _
  rw [realRoots_w,realRoots_w,e,e,sub_sub_sub_cancel_left,abs_sub_comm]

theorem join_left : Join 2 2 3 0 := ⟨by omega,by omega,by omega⟩

theorem join_right : Join 2 2 3 1 := ⟨by omega,by omega,by omega⟩

variable (r) in
/-- The stable sphere with two marks. -/
def pair : Stable 2 r := (chamber_connected (m := 2) (r := r)).nonempty.some

theorem pair_chamber : pair r ∈ chamber 2 r :=
  (chamber_connected (m := 2) (r := r)).nonempty.some_mem

variable (r) in
/-- The points 0 ≤ x ≤ 1 of the chamber, with x = 1-t. -/
def edge (t : unitInterval) : Stable 3 r :=
  if h : 0 < 1-(t : ℝ) ∧ 1-(t : ℝ) < 1 then (realRoots r (three (1-t) h)).toStable else
    if t = 0 then join_right.graft (pair r) (pair r) else join_left.graft (pair r) (pair r)

theorem edge_chamber (t : unitInterval) : edge r t ∈ chamber 3 r := by
  unfold edge
  split_ifs
  · exact (realRoots_positive _).chamber
  · exact Join.graft_chamber _ pair_chamber pair_chamber
  · exact Join.graft_chamber _ pair_chamber pair_chamber

theorem edge_zero : edge r 0 = join_right.graft (pair r) (pair r) := by
  unfold edge
  rw [dite_eq_right (by rw [Set.Icc.coe_zero]; norm_num),ite_eq_left rfl]

theorem edge_one : edge r 1 = join_left.graft (pair r) (pair r) := by
  unfold edge
  rw [dite_eq_right (by rw [Set.Icc.coe_one]; norm_num),ite_eq_right one_ne_zero]

theorem edge_mirror (t : unitInterval) : mirror (edge r (unitInterval.symm t)) = edge r t := by
  by_cases h₀ : t = 0
  · rw [h₀,unitInterval.symm_zero,edge_zero,edge_one,mirror_graft join_left join_right (by omega),
      Subsingleton.elim (mirror (pair r)) (pair r)]
  by_cases h₁ : t = 1
  · rw [h₁,unitInterval.symm_one,edge_zero,edge_one,mirror_graft join_right join_left (by omega),
      Subsingleton.elim (mirror (pair r)) (pair r)]
  have a : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun e => h₀ (Subtype.ext e.symm)
  have b : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun e => h₁ (Subtype.ext e)
  have k : 0 < 1-(t : ℝ) ∧ 1-(t : ℝ) < 1 := ⟨by linarith,by linarith⟩
  have s : ((unitInterval.symm t : unitInterval) : ℝ) = 1-t := unitInterval.coe_symm_eq t
  have k' : 0 < 1-((unitInterval.symm t : unitInterval) : ℝ) ∧
      1-((unitInterval.symm t : unitInterval) : ℝ) < 1 := by
    rw [s]
    exact ⟨by linarith,by linarith⟩
  unfold edge
  rw [dite_eq_left k,dite_eq_left k']
  rw [mirror_open,three_flip (r := r) k' (by rw [s]; exact ⟨by linarith,by linarith⟩)]
  congr 2
  apply Subtype.ext
  change ![0,1-(1-((unitInterval.symm t : unitInterval) : ℝ)),1] = ![0,1-(t : ℝ),1]
  rw [s]
  congr 2
  ring

end Four

end LeanK6.PeriodMaps.Spheres
end
