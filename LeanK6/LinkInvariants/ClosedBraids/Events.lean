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
public import LeanK6.LinkInvariants.ClosedBraids.Coordinates

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.SpatialBraid

open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo

variable {m : ℕ}

open LeanK6.PeriodMaps.Atlas
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def half (o t : I) : I :=
  ⟨(t.val + o.val) / 2, by constructor <;>
    linarith [t.property.1, t.property.2, o.property.1, o.property.2]⟩

theorem half_left (t : I) : half 0 t = Charts.firstHalf t := by
  apply Subtype.ext
  simp [half, Charts.firstHalf]

theorem half_right (t : I) : half 1 t = Charts.lastHalf t := rfl

theorem half_cover (s : I) : (∃ t, s = half 0 t) ∨ (∃ t, s = half 1 t) := by
  by_cases h : s.val ≤ 1/2
  · left
    refine ⟨⟨2*s.val, by constructor <;> linarith [s.property.1]⟩, Subtype.ext ?_⟩
    simp [half]
  · right
    refine ⟨⟨2*s.val-1, by constructor <;> linarith [s.property.2]⟩, Subtype.ext ?_⟩
    simp [half]

structure Event (m : ℕ) where
  time : I
  left : Fin m
  right : Fin m
  letter : Letter m

def Event.into (o : I) (g : Perm m) (e : Event m) : Event m :=
  ⟨half o e.time, g.symm e.left, g.symm e.right, e.letter⟩

def Event.center (e : Event m) : ℝ := e.letter.edge.i + 1/2

structure Crossing (b : I → Conf m) (e : Event m) : Prop where
  different : e.left ≠ e.right
  strands : ∃ g : Perm m, g e.letter.edge.l = e.left ∧ g e.letter.edge.r = e.right ∧
    ∀ k, k ≠ e.letter.edge.l → k ≠ e.letter.edge.r → (b e.time).val (g k) = (origin m).val k
  sign : depth (b e.time) e.right < depth (b e.time) e.left ↔ e.letter.over = true
  transverse : ∃ δ v : ℝ, 0 < δ ∧ 0 < v ∧ δ ≤ e.time.val ∧ e.time.val + δ ≤ 1 ∧
    ∀ t : I, |t.val - e.time.val| < δ →
      horizontal (b t) e.left = e.center + v * (t.val - e.time.val) ∧
      horizontal (b t) e.right = e.center - v * (t.val - e.time.val)
  unique : ∀ i j, i ≠ j → horizontal (b e.time) i = horizontal (b e.time) j →
    (i = e.left ∧ j = e.right) ∨ (i = e.right ∧ j = e.left)

structure Transcript (b : I → Conf m) (es : List (Event m)) : Prop where
  sorted : es.Pairwise (fun e f => e.time.val < f.time.val)
  checked : ∀ e ∈ es, Crossing b e
  complete : ∀ (t : I) i j, i ≠ j → horizontal (b t) i = horizontal (b t) j →
    ∃ e ∈ es, e.time = t

namespace Crossing

variable {b c : I → Conf m} {e f : Event m}

theorem inside (h : Crossing b e) : 0 < e.time.val ∧ e.time.val < 1 := by
  obtain ⟨δ, v, hd, _, hl, hr, _⟩ := h.transverse
  constructor <;> linarith

theorem tie (h : Crossing b e) :
    horizontal (b e.time) e.left = e.center ∧ horizontal (b e.time) e.right = e.center := by
  obtain ⟨δ, v, hd, _, _, _, hs⟩ := h.transverse
  simpa using hs e.time (by simpa using hd)

theorem into (h : Crossing b e) (o : I) (g : Perm m)
    (hc : ∀ t, c (half o t) = permute g (b t)) : Crossing c (e.into o g) := by
  refine ⟨g.symm.injective.ne h.different, ?_, ?_, ?_, ?_⟩
  · obtain ⟨p, hl, hr, hp⟩ := h.strands
    refine ⟨g.symm * p, by simp [Event.into, hl], by simp [Event.into, hr], ?_⟩
    intro i hi hj
    simp only [Event.into, hc]
    change (b e.time).val (g (g.symm (p i))) = _
    rw [Equiv.apply_symm_apply]
    exact hp _ hi hj
  · simpa only [Event.into, hc, depth_permute, Equiv.apply_symm_apply] using h.sign
  · obtain ⟨δ, v, hd, hv, hl, hr, hs⟩ := h.transverse
    refine ⟨δ / 2, 2 * v, by positivity, by positivity, ?_, ?_, ?_⟩
    · change δ / 2 ≤ (e.time.val + o.val) / 2
      linarith [o.property.1]
    · change (e.time.val + o.val) / 2 + δ / 2 ≤ 1
      linarith [o.property.2]
    intro s hδ
    change |s.val - (e.time.val + o.val) / 2| < δ / 2 at hδ
    rw [abs_lt] at hδ
    let t : I := ⟨2*s.val-o.val, by constructor <;> linarith⟩
    obtain ⟨hx, hy⟩ := hs t (by rw [abs_lt]; dsimp [t]; constructor <;> linarith)
    have eq : s = half o t := Subtype.ext (by dsimp [half, t]; ring)
    rw [eq, hc]
    simp only [Event.into, horizontal_permute, Equiv.apply_symm_apply, hx, hy,
      half, Event.center]
    constructor <;> ring
  · intro i j hij he
    simp only [Event.into, hc, horizontal_permute] at he
    simpa only [Event.into, Equiv.eq_symm_apply] using
      h.unique (g i) (g j) (g.injective.ne hij) he

end Crossing

def Letter.event (a : Letter m) : Event m := ⟨a.mark, a.edge.l, a.edge.r, a⟩

theorem Letter.crossing (a : Letter m) : Crossing a.travel a.event := by
  refine ⟨a.edge.ne, ⟨1, rfl, rfl, fun _ hl hr => a.unmoved _ hl hr⟩,
    a.depth_order, ⟨1/8, 2, by norm_num, by norm_num, ?_, ?_, a.local_formula⟩,
    fun i j h he => (a.ties _ h he).2⟩
  all_goals unfold Letter.event Letter.mark; split <;> norm_num

def events : List (Letter m) → List (Event m)
  | [] => []
  | a :: w => a.event.into 0 1 :: (events w).map (Event.into 1 a.edge.s)

@[simp] theorem events_letters (w : List (Letter m)) : (events w).map Event.letter = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [events, List.map_cons, List.map_map]
    exact congrArg (List.cons a) ih

theorem transcript (w : List (Letter m)) : Transcript (scan w) (events w) := by
  induction w with
  | nil =>
    refine ⟨by simp [events], by simp [events], ?_⟩
    exact fun t i j h he => (h (horizontal_injective _ he)).elim
  | cons a w ih =>
    have hl (t : I) : scan (a :: w) (half 0 t) = permute 1 (a.travel t) := by
      rw [half_left, scan_head, permute_one]
    have hr (t : I) : scan (a :: w) (half 1 t) = permute a.edge.s (scan w t) :=
      scan_tail a w t
    rw [events]
    constructor
    · rw [List.pairwise_cons, List.pairwise_map]
      constructor
      · intro f hf
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
        have h₁ := a.crossing.inside.2
        have h₂ := (ih.checked e he).inside.1
        change (a.event.time.val + 0) / 2 < (e.time.val + 1) / 2
        linarith
      · refine ih.sorted.imp ?_
        intro e f h
        simp only [Event.into, half]
        linarith
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact a.crossing.into 0 1 hl
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
        exact (ih.checked f hf).into _ _ hr
    · intro s i j hij he
      rcases half_cover s with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · rw [hl, permute_one] at he
        obtain rfl := (a.ties t hij he).1
        exact ⟨_, List.mem_cons_self, rfl⟩
      · rw [hr, horizontal_permute, horizontal_permute] at he
        obtain ⟨e, hem, het⟩ := ih.complete t _ _ (a.edge.s.injective.ne hij) he
        exact ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem hem), congrArg (half 1) het⟩

theorem Crossing.determined {b : I → Conf m} {e f : Event m}
    (he : Crossing b e) (hf : Crossing b f) (ht : e.time = f.time) : e = f := by
  have eq : horizontal (b e.time) e.left = horizontal (b e.time) e.right :=
    he.tie.1.trans he.tie.2.symm
  rw [ht] at eq
  rcases hf.unique _ _ he.different eq with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · have hc := he.tie.1
    rw [ht, hl, hf.tie.1] at hc
    have hn : e.letter.edge.i = f.letter.edge.i :=
      Nat.cast_injective (R := ℝ) (add_right_cancel hc.symm)
    have hs := he.sign
    rw [ht, hl, hr, hf.sign] at hs
    have hb : e.letter.over = f.letter.over := by
      cases e₁ : e.letter.over <;> cases e₂ : f.letter.over <;> simp [e₁, e₂] at hs ⊢
    rcases e with ⟨te, le, re, ⟨⟨ie, _⟩, be⟩⟩
    rcases f with ⟨tf, lf, rf, ⟨⟨jf, _⟩, bf⟩⟩
    simp only at ht hl hr hn hb
    subst_vars
    rfl
  · obtain ⟨δ, v, hd, hv, _, hm, he'⟩ := he.transverse
    obtain ⟨ε, u, hε, hu, _, _, hf'⟩ := hf.transverse
    obtain ⟨r, hr₁, hr₂⟩ := exists_between (lt_min hd hε)
    obtain ⟨hrd, hrε⟩ := lt_min_iff.mp hr₂
    let t : I := ⟨e.time.val + r, by constructor <;> linarith [e.time.property.1]⟩
    have et : t.val - e.time.val = r := by dsimp [t]; ring
    have ft : t.val - f.time.val = r := by rwa [← ht]
    obtain ⟨el, er⟩ := he' t (by rwa [et, abs_of_pos hr₁])
    obtain ⟨fl, fr⟩ := hf' t (by rwa [ft, abs_of_pos hr₁])
    rw [et, hl] at el
    rw [et, hr] at er
    rw [ft] at fl fr
    linarith [mul_pos hv hr₁, mul_pos hu hr₁]

namespace Transcript

variable {b : I → Conf m} {es fs : List (Event m)}

theorem nodup (h : Transcript b es) : es.Nodup := by
  refine h.sorted.imp ?_
  intro e f he ef
  exact he.ne (congrArg (fun a : Event m => a.time.val) ef)

theorem subset (he : Transcript b es) (hf : Transcript b fs) : es ⊆ fs := by
  intro e h
  have p := he.checked _ h
  obtain ⟨f, hmem, ht⟩ := hf.complete e.time e.left e.right p.different
    (p.tie.1.trans p.tie.2.symm)
  rw [p.determined (hf.checked _ hmem) ht.symm]
  exact hmem

theorem determined (he : Transcript b es) (hf : Transcript b fs) : es = fs := by
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h k => ((lt_asymm h k).elim))
    he.sorted hf.sorted ((List.perm_ext_iff_of_nodup he.nodup hf.nodup).mpr
      (fun _ => ⟨fun h => he.subset hf h, fun h => hf.subset he h⟩))

theorem recover (w : List (Letter m)) (h : Transcript (scan w) es) :
    es.map Event.letter = w := by rw [h.determined (transcript w), events_letters]

end Transcript

end LeanK6.Divisibility.SpatialBraid
end

