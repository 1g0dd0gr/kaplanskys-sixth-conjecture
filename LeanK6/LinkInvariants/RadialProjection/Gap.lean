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

public import LeanK6.LinkInvariants.RadialProjection.Lift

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

def gap (P : Leg m → ℝ → E3) (A B : Leg m) (y : ℝ) :=
  atY P A y 0 - atY P B y 0

structure Span (P : Leg m → ℝ → E3) (A B : Leg m) (a d : ℝ) : Prop where
  active : ∀ y ∈ Ioo a d, Zone P A y ∧ Zone P B y
  mono : StrictMonoOn (gap P A B) (Ioo a d)

theorem narrow {p : I → ℝ → Prop}
    (h : ∀ᶠ z in l ×ˢ 𝓝 y, p z.1 z.2) :
    ∃ a d, y ∈ Ioo a d ∧ ∀ᶠ i in l, ∀ z ∈ Ioo a d, p i z := by
  obtain ⟨A,hA,B,hB,z⟩ := eventually_prod_iff.mp h
  obtain ⟨a,d,c,w⟩ := mem_nhds_iff_exists_Ioo_subset.mp (show {x | B x} ∈ 𝓝 y from hB)
  exact ⟨a,d,c,hA.mono fun _ h _ he => z h (w he)⟩

theorem span (h : Follows l F P) (k : Tracks l F P) (u : Zone P A y) (v : Zone P B y)
    (r : ℝ) (p : 0 < skew r (deriv (P A) (pick P A y)))
    (q : skew r (deriv (P B) (pick P B y)) < 0) :
    ∃ a d, y ∈ Ioo a d ∧ ∀ᶠ i in l, Span (F i) A B a d := by
  obtain ⟨s,t,hs,ma⟩ := k A _ _ p
  obtain ⟨s',t',ht,mb⟩ := k B _ (-skew r) (by simpa using q)
  have w := (h.pull (tendsto_fst (g := 𝓝 y)))
  have xy : ∀ᶠ z : I × ℝ in l ×ˢ 𝓝 y,
      (Zone (F z.1) A z.2 ∧ Zone (F z.1) B z.2) ∧
      pick (F z.1) A z.2 ∈ Ioo s t ∧ pick (F z.1) B z.2 ∈ Ioo s' t' :=
    ((w.zone u tendsto_snd).and (w.zone v tendsto_snd)).and
      (((w.invert u tendsto_snd).eventually (isOpen_Ioo.eventually_mem hs)).and
       ((w.invert v tendsto_snd).eventually (isOpen_Ioo.eventually_mem ht)))
  obtain ⟨a,d,e,rng⟩ := narrow (p := fun i z =>
    (Zone (F i) A z ∧ Zone (F i) B z) ∧ pick (F i) A z ∈ Ioo s t ∧
      pick (F i) B z ∈ Ioo s' t') xy
  refine ⟨a,d,e,?_⟩
  filter_upwards [ma,mb,rng,h.approx] with i l m p f
  refine ⟨fun z hz => (p z hz).1,?_⟩
  intro x hx z hz xz
  obtain ⟨⟨xu,xv⟩,xa,xb⟩ := p x hx
  obtain ⟨⟨zu,zv⟩,za,zb⟩ := p z hz
  have g : skew r (atY (F i) A x) < skew r (atY (F i) A z) :=
    l xa za (f.pick_lt xu zu xz)
  have j : -skew r (atY (F i) B x) < -skew r (atY (F i) B z) :=
    m xb zb (f.pick_lt xv zv xz)
  rw [skew_apply,skew_apply,(f.present xu).2,(f.present zu).2] at g
  rw [skew_apply,skew_apply,(f.present xv).2,(f.present zv).2] at j
  unfold gap
  linarith only [g,j]

theorem gap_cont (h : Rising P) (p : Zone P A y) (q : Zone P B y) :
    ContinuousAt (gap P A B) y :=
  (coord_limit (h.atY_tendsto p) 0).sub (coord_limit (h.atY_tendsto q) 0)

theorem gap_limit (h : Follows l F P) (p : Zone P A y) (q : Zone P B y) :
    Tendsto (fun i => gap (F i) A B y) l (𝓝 (gap P A B y)) :=
  (coord_limit (h.eval p tendsto_const_nhds) 0).sub (coord_limit (h.eval q tendsto_const_nhds) 0)

end LeanK6.Divisibility.Radial
end

