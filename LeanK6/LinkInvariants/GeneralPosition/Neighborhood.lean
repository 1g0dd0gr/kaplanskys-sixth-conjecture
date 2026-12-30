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
public import LeanK6.LinkInvariants.GeneralPosition.Tests
public import Mathlib.Basic.Finite.Sum

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.LinkPosition

variable {V : Type*}

open Filter Topology

variable {α : Type*} {l : Filter α} {X Y Z : α → V → ℝ} {x y z : V → ℝ}
  {σ : Equiv.Perm V} {i j : V} {t : ℝ} {T : α → ℝ}

theorem tends_coord (A : Tendsto X l (𝓝 x)) (i : V) :
    Tendsto (fun a => X a i) l (𝓝 (x i)) := tendsto_pi_nhds.mp A i

theorem tends_slope (A : Tendsto X l (𝓝 x)) (B : Tendsto Y l (𝓝 y)) (ne : y i ≠ y j) :
    Tendsto (fun a => slope (X a) (Y a) i j) l (𝓝 (slope x y i j)) :=
  ((tends_coord A j).sub (tends_coord A i)).div
    ((tends_coord B j).sub (tends_coord B i)) (sub_ne_zero.mpr ne.symm)

theorem tends_xAt (A : Tendsto X l (𝓝 x)) (B : Tendsto Y l (𝓝 y)) (ne : y i ≠ y j)
    (C : Tendsto T l (𝓝 t)) :
    Tendsto (fun a => xAt (X a) (Y a) i j (T a)) l (𝓝 (xAt x y i j t)) :=
  (tends_coord A i).add ((tends_slope A B ne).mul (C.sub (tends_coord B i)))

theorem tends_level (A : Tendsto X l (𝓝 x)) (B : Tendsto Y l (𝓝 y)) (r : Regular x y)
    (p : Pairing V) :
    Tendsto (fun a => p.level (X a) (Y a)) l (𝓝 (p.level x y)) := by
  have ne := r.inj.ne p.ab
  have ne' := r.inj.ne p.cd
  have gap := (tends_xAt A B ne (tendsto_const_nhds (x := (0 : ℝ)))).sub
    (tends_xAt A B ne' (tendsto_const_nhds (x := (0 : ℝ))))
  exact gap.neg.div ((tends_slope A B ne).sub (tends_slope A B ne'))
    (sub_ne_zero.mpr (r.parallel p))

theorem tends_site (A : Tendsto X l (𝓝 x)) (B : Tendsto Y l (𝓝 y)) (r : Regular x y)
    (p : Site V) :
    Tendsto (fun a => siteHeight (X a) (Y a) p) l (𝓝 (siteHeight x y p)) := by
  cases p with
  | inl i => exact tends_coord B i
  | inr p => exact tends_level A B r p

theorem eventually_ne_of_limits {F G : α → ℝ} {u v : ℝ} (a : Tendsto F l (𝓝 u))
    (b : Tendsto G l (𝓝 v)) (ne : u ≠ v) :
    ∀ᶠ z in l, F z ≠ G z := by
  rcases lt_or_gt_of_ne ne with h|h
  · exact (a.eventually_lt b h).mono fun _ e => e.ne
  · exact (b.eventually_lt a h).mono fun _ e => e.ne'

theorem eventually_regular [Finite V] (A : Tendsto X l (𝓝 x)) (B : Tendsto Y l (𝓝 y))
    (r : Regular x y) : ∀ᶠ a in l, Regular (X a) (Y a) := by
  have inj : ∀ᶠ a in l, ∀ i j, i ≠ j → Y a i ≠ Y a j := by
    simp only [eventually_all]
    exact fun i j ne => eventually_ne_of_limits (tends_coord B i) (tends_coord B j) (r.inj.ne ne)
  have triple : ∀ᶠ a in l, ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      xAt (X a) (Y a) i j (Y a k) ≠ X a k := by
    simp only [eventually_all]
    exact fun i j k ij ik jk =>
      eventually_ne_of_limits (tends_xAt A B (r.inj.ne ij) (tends_coord B k))
        (tends_coord A k) (r.triple i j k ij ik jk)
  have parallel : ∀ᶠ a in l, ∀ p : Pairing V,
      slope (X a) (Y a) p.a p.b ≠ slope (X a) (Y a) p.c p.d := by
    simp only [eventually_all]
    exact fun p => eventually_ne_of_limits (tends_slope A B (r.inj.ne p.ab))
      (tends_slope A B (r.inj.ne p.cd)) (r.parallel p)
  have vertex : ∀ᶠ a in l, ∀ (p : Pairing V) i, p.level (X a) (Y a) ≠ Y a i := by
    simp only [eventually_all]
    exact fun p i => eventually_ne_of_limits (tends_level A B r p) (tends_coord B i) (r.vertex p i)
  have uniq : ∀ᶠ a in l, ∀ p q : Pairing V, ¬ p.Same q →
      p.level (X a) (Y a) ≠ q.level (X a) (Y a) := by
    simp only [eventually_all]
    exact fun p q ne => eventually_ne_of_limits (tends_level A B r p) (tends_level A B r q)
      (fun e => ne (r.unique p q e))
  filter_upwards [inj,triple,parallel,vertex,uniq] with a ha hb hc hd he
  exact ⟨fun i j e => by_contra fun ne => ha i j ne e,hb,hc,hd,
    fun p q e => by_contra fun ne => he p q ne e⟩

theorem eventually_order [Finite V] (A : Tendsto X l (𝓝 x)) (B : Tendsto Y l (𝓝 y))
    (C : Tendsto Z l (𝓝 z)) (r : Regular x y) (s : NoShort σ) :
    ∀ᶠ a in l, ∀ p i j, LeftOf σ z y (siteHeight x y p) i j →
      LeftOf σ (Z a) (Y a) (siteHeight (X a) (Y a) p) i j := by
  simp only [eventually_all]
  intro p i j h
  have t := tends_site A B r p
  exact (tends_xAt C B (r.inj.ne (s.step i)) t).eventually_lt
    (tends_xAt C B (r.inj.ne (s.step j)) t) h

theorem eventually_signs [Finite V] (A : Tendsto X l (𝓝 x)) (B : Tendsto Y l (𝓝 y))
    (C : Tendsto Z l (𝓝 z)) (r : Regular x y) (s : NoShort σ) :
    ∀ᶠ a in l, Signs σ x y z (X a) (Y a) (Z a) := by
  have levels : ∀ᶠ a in l, ∀ p q, siteHeight x y p < siteHeight x y q →
      siteHeight (X a) (Y a) p < siteHeight (X a) (Y a) q := by
    simp only [eventually_all]
    exact fun p q lt => (tends_site A B r p).eventually_lt (tends_site A B r q) lt
  have slopes : ∀ᶠ a in l, ∀ i j, edgeSlope σ x y i < edgeSlope σ x y j →
      edgeSlope σ (X a) (Y a) i < edgeSlope σ (X a) (Y a) j := by
    simp only [eventually_all]
    exact fun i j lt => (tends_slope A B (r.inj.ne (s.step i))).eventually_lt
      (tends_slope A B (r.inj.ne (s.step j))) lt
  filter_upwards [eventually_regular A B r,levels,slopes,eventually_order A B A r s,
    eventually_order A B C r s] with a reg hs hp ho hz
  exact ⟨s,r,reg,hs,hp,ho,hz⟩

abbrev Coordinates (V : Type*) := (V → ℝ) × (V → ℝ) × (V → ℝ)

theorem signs_nhds [Finite V] (r : Regular x y) (s : NoShort σ) (z : V → ℝ) :
    ∀ᶠ P : Coordinates V in 𝓝 (x,y,z), Signs σ x y z P.1 P.2.1 P.2.2 :=
  eventually_signs (X := fun P : Coordinates V => P.1) (Y := fun P => P.2.1)
    (Z := fun P => P.2.2) continuous_fst.continuousAt
    continuous_snd.fst.continuousAt continuous_snd.snd.continuousAt r s

theorem signs_radius [Finite V] (r : Regular x y) (s : NoShort σ) (z : V → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ X Y Z : V → ℝ,
      (∀ i, |X i - x i| < ε) → (∀ i, |Y i - y i| < ε) → (∀ i, |Z i - z i| < ε) →
      Signs σ x y z X Y Z := by
  let _ := Fintype.ofFinite V
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (signs_nhds r s z)
  refine ⟨ε,hε,fun X Y Z hx hy hz => h (y := (X,Y,Z)) ?_⟩
  simp only [Prod.dist_eq,max_lt_iff,dist_pi_lt_iff hε,Real.dist_eq]
  exact ⟨hx,hy,hz⟩

end LeanK6.Divisibility.LinkPosition
end

