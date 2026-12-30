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

public import LeanK6.Moduli.MarkedSpheres.Twists

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

variable {t s n a : ℕ} (J : Join t s n a)

theorem sign_preserved {m k : ℕ} (f : Fin m → Fin k) {i j : Fin m}
    (inc : i < j → f i < f j) (dec : j < i → f j < f i) : sign (f i) (f j) = sign i j := by
  rcases lt_trichotomy i j with h|h|h
  · simp [sign,h.le,(inc h).le]
  · subst j
    simp [sign]
  simp [sign,h.not_ge,(dec h).not_ge]

theorem sign_out {i j : Fin n} (h : ¬ (i ∈ run n a s ∧ j ∈ run n a s)) :
    sign (J.out i) (J.out j) = sign i j :=
  sign_preserved J.out (fun q => J.out_lt q h) (fun q => J.out_lt q (fun z => h z.symm))

theorem sign_into {i j : Fin n} (hi : i ∈ run n a s) (hj : j ∈ run n a s) :
    sign (J.into i) (J.into j) = sign i j :=
  sign_preserved J.into (fun q => J.into_lt q hi hj) (fun q => J.into_lt q hj hi)

theorem project_graft [NeZero r] (x : Stable t r) (y : Stable s r) :
    project (J.graft x y) = J.ratio (project x) (project y) := by
  funext i k j
  rw [project,J.graft_val,Join.ratio,Join.ratio]
  by_cases hij : i ∈ run n a s ∧ j ∈ run n a s
  · rw [ite_eq_left hij,ite_eq_left hij]
    by_cases hk : k ∈ run n a s
    · rw [ite_eq_left hk,ite_eq_left hk,project,sign_into J hij.1 hk,sign_into J hij.1 hij.2]
    rw [ite_eq_right hk,ite_eq_right hk]
    by_cases e : i = j
    · simp [e,zero_pow (NeZero.ne r)]
    simp [e]
  rw [ite_eq_right hij,ite_eq_right hij,project,sign_out J hij]
  by_cases h : i ∈ run n a s ∧ k ∈ run n a s
  · rw [J.out_same h.1 h.2,stable_zero]
    simp [zero_pow (NeZero.ne r)]
  rw [sign_out J h]

theorem labelled_clutch [NeZero r] (p : Labelled t r) (q : Labelled s r) :
    project (J.glue p q).proj = J.ratio (project p.proj) (project q.proj) := by
  rw [J.glue_proj,project_graft]

def clutch (C : Curves t) (D : Curves s) : Curves n :=
  forget (J.graft ((forget_surjective 1 C).choose) ((forget_surjective 1 D).choose))

theorem clutch_coords (C : Curves t) (D : Curves s) :
    Curves.coords (clutch J C D) = J.ratio (Curves.coords C) (Curves.coords D) := by
  rw [clutch,coords_forget,project_graft,← coords_forget,← coords_forget,
    (forget_surjective 1 C).choose_spec,(forget_surjective 1 D).choose_spec]

theorem clutch_continuous : Continuous fun p : Curves t × Curves s => clutch J p.1 p.2 := by
  apply embedding.isInducing.continuous_iff.mpr
  simp only [Function.comp_def,clutch_coords]
  exact J.ratio_continuous.comp ((embedding.continuous.comp continuous_fst).prodMk
    (embedding.continuous.comp continuous_snd))

theorem clutch_forget [NeZero r] (p : Labelled t r) (q : Labelled s r) :
    forget (J.glue p q).proj = clutch J (forget p.proj) (forget q.proj) := by
  apply Curves.injective
  rw [clutch_coords,coords_forget,coords_forget,coords_forget,labelled_clutch]

def Grafted (C : Tree t) (D : Tree s) (G : Tree n) : Prop := G.coord = J.ratio C.coord D.coord

theorem reconstruct_graft [NeZero r] (p : Labelled t r) (q : Labelled s r) :
    Grafted J (reconstruct p.proj) (reconstruct q.proj) (reconstruct (J.glue p q).proj) := by
  rw [Grafted,reconstruct_coord,reconstruct_coord,reconstruct_coord,labelled_clutch]

end LeanK6.Divisibility.Moduli
end
