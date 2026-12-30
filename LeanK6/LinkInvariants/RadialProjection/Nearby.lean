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

public import LeanK6.LinkInvariants.RadialProjection.Ends

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Radial
open SpatialBraid LinkLimit LinkApprox Framing LeanK6.Statements.Links
open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo
open Set Filter Topology Function Annulus Annulus.Leg
open scoped Classical ContDiff Real
variable {m n : ℕ} {g : Equiv.Perm (Fin m)} {b : Travel g} {i j : Fin m}
    {s t u r a d ε y z : ℝ} {I J C : Type*} {l : Filter I} {k : Filter J}
    {D : Type} {es : List (SpatialBraid.Event m)} {e f : SpatialBraid.Event m} {A B : Leg m}
    {P Q : Leg m → ℝ → E3} {F : I → Leg m → ℝ → E3}

def Pair (e : Event m) (A B : Leg m) :=
  (A = rise e.left ∧ B = rise e.right) ∨ (A = rise e.right ∧ B = rise e.left)

variable {U : J → I} {S T : J → ℝ} {Y : I → Event m → ℝ}

def Account (es : List (Event m)) (y : Event m → ℝ) (A B : Leg m) (z : ℝ) :=
  ∃ e ∈ es, z = y e ∧ Pair e A B

theorem known_near (h : Thin b ε es) (w : Follows l F (arc b ε)) (r : Tracks l F (arc b ε))
    (z : Located l F b ε es Y) (p : Tendsto U k l) (he : e ∈ es)
    (s : Tendsto S k (𝓝 (moment e))) (v : Pair e A B) :
    ∀ᶠ j in k, Meet (F (U j)) A B (F (U j) A (S j) 1) →
      Account es (Y (U j)) A B (F (U j) A (S j) 1) := by
  obtain ⟨a,d,q,kw⟩ := follows_span h he w r
  have xy : arc b ε A (moment e) 1 = level b ε e := by
    rcases v with ⟨rfl,_⟩|⟨rfl,_⟩
    · rfl
    exact (center_tie (h.transcript.checked _ he) ε).2.symm
  have lim := coord_limit ((w.tends A).along p s) 1
  rw [xy] at lim
  have nb := isOpen_Ioo.eventually_mem q
  filter_upwards [p.eventually kw,p.eventually z.marked,lim.eventually nb,
    ((z.tends e he).comp p).eventually nb] with j span mark in₁ in₂ hit
  refine ⟨e,he,?_,v⟩
  apply span.unique in₁ in₂ _ (mark e he).switch.toMeet
  rcases v with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hit
  · exact hit.symm

theorem meet_from (h : Rising P) (hs : s ∈ core) (ht : t ∈ core)
    (xy : SameXY (P A s) (P B t)) :
    Meet P A B (P A s 1) := by
  refine ⟨h.inside A hs,xy.2.symm ▸ h.inside B ht,?_⟩
  rw [h.eq A (Ioo_subset_Icc_self hs) rfl,h.eq B (Ioo_subset_Icc_self ht) xy.2.symm]
  exact xy.1

theorem no_tie {X Y : J → E3} {x y : E3}
    (a : Tendsto X k (𝓝 x)) (d : Tendsto Y k (𝓝 y)) (h : ¬ SameXY x y) :
    ∀ᶠ j in k, ¬ SameXY (X j) (Y j) := by
  have hn (i : Fin 3) (n : x i ≠ y i) : ∀ᶠ j in k, X j i ≠ Y j i :=
    (((coord_limit a i).sub (coord_limit d i)).eventually_ne (sub_ne_zero.mpr n)).mono
      fun _ e => sub_ne_zero.mp e
  by_cases u : x 0 = y 0
  · have n : x 1 ≠ y 1 := fun e => h ⟨u,e⟩
    exact (hn 1 n).mono fun _ e v => e v.2
  exact (hn 0 u).mono fun _ e v => e v.1

theorem account_near (h : Thin b ε es) (w : Follows l F (arc b ε)) (r : Tracks l F (arc b ε))
    (j : ∀ᶠ i in l, Joined g (F i)) (z : Located l F b ε es Y) (p : Tendsto U k l)
    (ss : Tendsto S k (𝓝 s)) (tt : Tendsto T k (𝓝 t))
    (hs : s ∈ band) (ht : t ∈ band) (ne : A ≠ B) :
    ∀ᶠ i in k, S i ∈ core → T i ∈ core →
      SameXY (F (U i) A (S i)) (F (U i) B (T i)) →
        Account es (Y (U i)) A B (F (U i) A (S i) 1) := by
  by_cases xy : SameXY (arc b ε A s) (arc b ε B t)
  · cases A with
    | rise a =>
      cases B with
      | rise c =>
        obtain ⟨e,he,rfl,rfl,v⟩ := right_same h hs ht (fun r => ne (congrArg rise r)) xy
        have pair : Pair e (rise a) (rise c) := by simpa [Pair] using v
        filter_upwards [known_near h w r z p he ss pair,p.eventually w.approx] with i y m u q x
        exact y (meet_from m u q x)
      | fall c =>
        rcases left_right_tie h hs ht xy with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
        · exact (bottom_free h r j a p ss tt).mono fun _ g u q x => ((g u q).ne x.1.symm).elim
        · exact (top_free h r j a p ss tt).mono fun _ g u q x => ((g u q).ne x.1.symm).elim
    | fall a =>
      cases B with
      | rise c =>
        rcases left_right_tie h ht hs xy.symm with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
        · exact (bottom_free h r j _ p tt ss).mono fun _ g u q x => ((g q u).ne x.1).elim
        · exact (top_free h r j _ p tt ss).mono fun _ g u q x => ((g q u).ne x.1).elim
      | fall c => exact (ne (congrArg fall (left_same h.pos hs ht xy))).elim
  exact (no_tie ((w.tends A).along p ss) ((w.tends B).along p tt) xy).mono
    fun _ e _ _ v => (e v).elim

end LeanK6.Divisibility.Radial
end

