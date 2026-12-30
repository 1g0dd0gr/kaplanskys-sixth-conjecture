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

public import LeanK6.LinkInvariants.HeightIntervals.Collapse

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

def bend (σ : Equiv.Perm V) (x y : V → ℝ) (i : V) : ℝ :=
  (x (σ i) - x i) * (y (σ (σ i)) - y (σ i)) -
    (y (σ i) - y i) * (x (σ (σ i)) - x (σ i))

def Lane (σ : Equiv.Perm V) (x y : V → ℝ) (v : V) : Prop :=
  x v < x (σ v) ∧ ∀ i, Active σ y i (y v) →
   edgeAt σ x y i (y v) < x v ∨ x (σ v) < edgeAt σ x y i (y v)

structure ClearLane (σ : Equiv.Perm V) (x y : V → ℝ) (v : V) : Prop where
  short : NoShort σ
  tie : SingleTie y v (σ v)
  lane : Lane σ x y v
  single : ∀ i j, Active σ y i (y v) → Active σ y j (y v) → i ≠ j →
    edgeAt σ x y i (y v) ≠ edgeAt σ x y j (y v)
  bent : ∀ i, bend σ x y i ≠ 0

theorem SingleTie.ne (t : SingleTie y v (σ v)) (s : NoShort σ) (hi : i ≠ v) :
    y i ≠ y (σ i) := by
  intro eq
  exact hi (s.edge_eq (t.2.2 _ _ (s.step i) eq)).symm

theorem SingleTie.only (t : SingleTie y v (σ v)) (e : y i = y v) :
    i = v ∨ i = σ v := by
  by_cases ne : i = v
  · exact .inl ne
  rcases t.2.2 _ _ ne e with a|a
  · exact .inl a.1.symm
  exact .inr a.2.symm

theorem single_probe (s : NoShort σ) (h : i ≠ j)
    (a : Active σ y i t) :
    ∃ x : V → ℝ, edgeAt σ x y i t ≠ edgeAt σ x y j t := by
  have ne := s.step i
  have ⟨p,q⟩ := a.fraction_mem
  by_cases e : σ j = i
  · have g : j ≠ σ i := by
      intro g
      exact s.twice j (g.trans (congrArg σ e.symm))
    refine ⟨probe (σ i),?_⟩
    rw [← coord_fraction,← coord_fraction]
    simpa [coord,probe,e,g,ne] using p.ne'
  refine ⟨probe i,?_⟩
  rw [← coord_fraction,← coord_fraction]
  simpa [coord,probe,e,h.symm,ne.symm] using (sub_pos.mpr q).ne'

theorem bend_probe (s : NoShort σ) (h : SingleTie y v (σ v)) (i : V) :
    ∃ x : V → ℝ, bend σ x y i ≠ 0 := by
  have e := s.step i
  have f := s.step (σ i)
  have g := s.twice i
  by_cases eq : i = v
  · have d := h.ne s (show σ i ≠ v from eq ▸ (s.step v).symm)
    refine ⟨probe i,?_⟩
    simpa [bend,probe,e.symm,g.symm] using (sub_ne_zero.mpr d)
  refine ⟨probe (σ (σ i)),?_⟩
  simpa [bend,probe,g,f] using (sub_ne_zero.mpr (h.ne s eq))

theorem typical_lane [Fintype V] (s : NoShort σ) (h : SingleTie y v (σ v)) :
    Typical (fun x : V → ℝ =>
      (∀ i j, Active σ y i (y v) → Active σ y j (y v) → i ≠ j →
        edgeAt σ x y i (y v) ≠ edgeAt σ x y j (y v)) ∧ ∀ i, bend σ x y i ≠ 0) := by
  apply typical_and
  · apply typical_all
    intro i
    apply typical_all
    intro j
    apply typical_all
    intro a
    apply typical_all
    intro _
    apply typical_all
    intro n
    exact typical_ne (analytic_xAt y i (σ i) _) (analytic_xAt y j (σ j) _) (single_probe s n a)
  apply typical_all
  intro i
  apply typical_ne _ (fun _ => analyticAt_const) (bend_probe s h i)
  intro x
  exact (((analytic_coord (σ i) x).fun_sub (analytic_coord i x)).fun_mul analyticAt_const).fun_sub
    (analyticAt_const.fun_mul ((analytic_coord (σ (σ i)) x).fun_sub (analytic_coord (σ i) x)))


variable [Finite V]

theorem Lane.open_near (h : Lane σ x y v) : ∀ᶠ X in 𝓝 x, Lane σ X y v := by
  have f : Tendsto id (𝓝 x) (𝓝 x) := tendsto_id
  refine ((tends_coord f _).eventually_lt (tends_coord f _) h.1).and ?_
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro a
  have g := tends_xAt f (tendsto_const_nhds (x:=y)) a.ne (tendsto_const_nhds (x:=y v))
  rcases h.2 i a with e|e
  · exact (g.eventually_lt (tends_coord f v) e).mono fun _ p => .inl p
  exact ((tends_coord f (σ v)).eventually_lt g e).mono fun _ p => .inr p

def spread (σ : Equiv.Perm V) (x : V → ℝ) (v : V) (d : ℝ) (i : V) :=
  if i = v then x i - d else if i = σ v then x i else x i + d

omit [Finite V] in
theorem spread_tends (σ : Equiv.Perm V) (x : V → ℝ) (v : V) :
    Tendsto (spread σ x v) (𝓝[>] 0) (𝓝 x) := by
  have h : Continuous (spread σ x v) := by
    apply continuous_pi
    intro i
    unfold spread
    split_ifs <;> fun_prop
  have g := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  rw [show spread σ x v 0 = x by funext i; simp [spread]] at g
  exact g

theorem spread_lane (h : SingleTie y v (σ v)) (e : x v = x (σ v)) :
    ∀ᶠ d in 𝓝[>] 0, Lane σ (spread σ x v d) y v := by
  refine Eventually.and ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with d hd
    simpa [spread,h.1.symm,← e] using (show 0 < d from hd)
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro a
  by_cases c : edgeAt σ x y i (y v) < x v
  · have g := spread_tends σ x v
    exact ((tends_xAt g (tendsto_const_nhds (x:=y)) a.ne (tendsto_const_nhds (x:=y v))).eventually_lt
      (tends_coord g v) c).mono fun _ p => .inl p
  have n : i ≠ v := fun f => a.ne_first (congrArg y f.symm)
  have m : i ≠ σ v := fun f => a.ne_first (h.2.1.trans (congrArg y f.symm))
  have n' : σ i ≠ v := fun f => a.ne_second (congrArg y f.symm)
  have m' : σ i ≠ σ v := σ.injective.ne n
  filter_upwards [self_mem_nhdsWithin] with d hd
  right
  have g : edgeAt σ (spread σ x v d) y i (y v) = edgeAt σ x y i (y v) + d := by
    simp [edgeAt,xAt,LinkPosition.slope,spread,n,m,n',m']
    ring
  rw [g,show spread σ x v d (σ v) = x (σ v) by simp [spread,h.1.symm],← e]
  exact lt_add_of_le_of_pos (not_lt.mp c) hd

theorem clear_near (s : NoShort σ) (h : SingleTie y v (σ v)) (e : x v = x (σ v))
    {S : Set (V → ℝ)} (p : S ∈ 𝓝 x) : ∃ X ∈ S, ClearLane σ X y v := by
  let := Fintype.ofFinite V
  obtain ⟨d,m,g⟩ := ((spread_tends σ x v).eventually (eventually_mem_nhds_iff.mpr p) |>.and (spread_lane h e)).exists
  obtain ⟨X,⟨hx,l⟩,t,b⟩ := mem_closure_iff_nhds.mp ((typical_lane s h).2 _)
    (S ∩ {q | Lane σ q y v}) (inter_mem m g.open_near)
  exact ⟨X,hx,s,h,l,t,b⟩

end LeanK6.Divisibility.Slabs
end

