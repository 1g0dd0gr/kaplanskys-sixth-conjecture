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

public import LeanK6.LinkInvariants.HeightIntervals.Outside

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

namespace LeanK6.Divisibility.Slabs
open LinkPosition Set Filter Topology
open scoped Classical
variable {V : Type*} {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ}
    {i j k v : V} {a b c t u h : ℝ}

structure OnLane (σ : Equiv.Perm V) (v : V) (x y X Y : V → ℝ) (t : ℝ) : Prop where
  lower : ∀ i, y i < y v → Y i < t
  upper : ∀ i, y v < y i → t < Y i
  order : ∀ i j, i ≠ v → j ≠ v → LeftOf σ x y (y v) i j → LeftOf σ X Y t i j

structure NearLane (σ : Equiv.Perm V) (v : V) (x y X Y : V → ℝ) : Prop where
  lane : ClearLane σ x y v
  reg : Regular X Y
  same : ∀ i, i ≠ v → up σ Y i = up σ y i
  all : ∀ t, ¬Outside σ Y v t → OnLane σ v x y X Y t

namespace OnLane

variable (q : OnLane σ v x y X Y t)
include q

theorem through (a : Active σ y i (y v)) : Active σ Y i t :=
  a.imp (fun p => ⟨q.lower _ p.1,q.upper _ p.2⟩) (fun p => ⟨q.lower _ p.1,q.upper _ p.2⟩)

theorem center (e : Y i = t) : y i = y v := by
  rcases lt_trichotomy (y i) (y v) with h|h|h
  · exact ((q.lower _ h).ne e).elim
  · exact h
  exact ((q.upper _ h).ne' e).elim

theorem reaches (a : Active σ Y i t) : Touches σ y (y v) i := by
  have l (j : V) (h : Y j < t) : y j ≤ y v := le_of_not_gt fun b => (q.upper _ b).not_gt h
  have u (j : V) (h : t < Y j) : y v ≤ y j := le_of_not_gt fun b => (q.lower _ b).not_gt h
  exact a.imp (fun h => ⟨l _ h.1,u _ h.2⟩) (fun h => ⟨l _ h.1,u _ h.2⟩)

theorem other (a : Active σ Y i t) (h : SingleTie y v (σ v)) (n : i ≠ v) :
    Active σ y i (y v) ∨ i = σ.symm v ∨ i = σ v := by
  rcases (q.reaches a).cases with e|e|e
  · exact .inl e
  · exact .inr (.inr ((h.only e).resolve_left n))
  exact .inr (.inl (σ.symm_apply_eq.mpr ((h.only e).resolve_right (σ.injective.ne n)).symm).symm)

end OnLane

section
variable {I : Type*} {l : Filter I} {F G : I → V → ℝ} {T : I → ℝ} [Finite V]

theorem eventually_onLane (u : ClearLane σ x y v)
    (f : Tendsto F l (𝓝 x)) (g : Tendsto G l (𝓝 y)) (d : Tendsto T l (𝓝 (y v))) :
    ∀ᶠ w in l, OnLane σ v x y (F w) (G w) (T w) := by
  have m : ∀ᶠ w in l, ∀ i j, i ≠ v → j ≠ v → LeftOf σ x y (y v) i j →
      LeftOf σ (F w) (G w) (T w) i j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    exact preserve_lt _ _ (tends_xAt f g (u.tie.ne u.short a) d)
      (tends_xAt f g (u.tie.ne u.short b) d)
  filter_upwards [eventually_all.mpr fun i => preserve_lt _ _ (tends_coord g i) d,
    eventually_all.mpr fun i => preserve_lt _ _ d (tends_coord g i),m] with w a b e
  exact ⟨a,b,e⟩

theorem eventually_nearLane (u : ClearLane σ x y v)
    (f : Tendsto F l (𝓝 x)) (g : Tendsto G l (𝓝 y)) :
    ∀ᶠ w in l, Regular (F w) (G w) → NearLane σ v x y (F w) (G w) := by
  have e := eventually_onLane (l:=l ×ˢ 𝓝 (y v)) u (f.comp tendsto_fst)
    (g.comp tendsto_fst) tendsto_snd
  obtain ⟨p,hp,q,hq,he⟩ := Filter.eventually_prod_iff.mp e
  obtain ⟨a,b,m,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp hq
  have o : ∀ᶠ w in l, ∀ i, i ≠ v → up σ (G w) i = up σ y i := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun s => ?_
    rcases lt_or_gt_of_ne (u.tie.ne u.short s) with r|r
    · filter_upwards [(tends_coord g _).eventually_lt (tends_coord g _) r] with w z
      simp [LinkPosition.up,z,r]
    filter_upwards [(tends_coord g _).eventually_lt (tends_coord g _) r] with w z
    simp [LinkPosition.up,z.not_gt,r.not_gt]
  have m' : y (σ v) ∈ Ioo a b := u.tie.2.1 ▸ m
  filter_upwards [hp,o,(tends_coord g v).eventually (isOpen_Ioo.eventually_mem m),
    (tends_coord g (σ v)).eventually (isOpen_Ioo.eventually_mem m')] with w s t e e' r
  refine ⟨u,r,t,fun k l => he s (h ⟨?_,?_⟩)⟩
  · exact lt_of_not_ge fun z => l (.inl ⟨z.trans_lt e.1,z.trans_lt e'.1⟩)
  exact lt_of_not_ge fun z => l (.inr ⟨e.2.trans_le z,e'.2.trans_le z⟩)
end

end LeanK6.Divisibility.Slabs
end

