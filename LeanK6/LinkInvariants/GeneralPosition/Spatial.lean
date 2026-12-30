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
public import LeanK6.LinkInvariants.GeneralPosition.Scan

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.LinkPosition

variable {V : Type*}

def fraction (σ : Equiv.Perm V) (y : V → ℝ) (i : V) (t : ℝ) : ℝ :=
  (t - y i) / (y (σ i) - y i)

def coord (σ : Equiv.Perm V) (x : V → ℝ) (i : V) (u : ℝ) : ℝ :=
  (1 - u) * x i + u * x (σ i)

def InteriorsDisjoint (σ : Equiv.Perm V) (x y z : V → ℝ) : Prop :=
  ∀ i j, ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo (0 : ℝ) 1,
    coord σ x i u = coord σ x j v →
    coord σ y i u = coord σ y j v →
    coord σ z i u = coord σ z j v → i = j

def DepthSeparated (σ : Equiv.Perm V) (x y z : V → ℝ) : Prop :=
  ∀ i j t, Hit σ x y i j t → edgeAt σ z y i t ≠ edgeAt σ z y j t

def StrictDepth (σ : Equiv.Perm V) (y z : V → ℝ) (e : Event V) : Prop :=
  ∀ i j over, e.move = .cross i j over →
    if over then edgeAt σ z y j e.height < edgeAt σ z y i e.height
    else edgeAt σ z y i e.height < edgeAt σ z y j e.height

variable {σ : Equiv.Perm V} {x y z : V → ℝ} {i j : V} {t u v : ℝ}
  {l : List (Event V)} {e : Event V}

theorem coord_fraction (σ : Equiv.Perm V) (x y : V → ℝ) (i : V) (t : ℝ) :
    coord σ x i (fraction σ y i t) = edgeAt σ x y i t := by
  unfold coord fraction edgeAt xAt slope
  simp only [div_eq_mul_inv]
  ring

theorem coord_height (ne : y i ≠ y (σ i)) (t : ℝ) :
    coord σ y i (fraction σ y i t) = t := by
  have nz := sub_ne_zero.mpr ne.symm
  unfold coord fraction
  field_simp
  ring

theorem fraction_coord (ne : y i ≠ y (σ i)) (u : ℝ) :
    fraction σ y i (coord σ y i u) = u := by
  have nz := sub_ne_zero.mpr ne.symm
  unfold coord fraction
  field_simp
  ring

theorem edgeAt_coord (ne : y i ≠ y (σ i)) (x : V → ℝ) (u : ℝ) :
    edgeAt σ x y i (coord σ y i u) = coord σ x i u := by
  rw [← coord_fraction, fraction_coord ne]

theorem Active.ne (a : Active σ y i t) : y i ≠ y (σ i) :=
  a.elim (fun p => (p.1.trans p.2).ne) (fun p => (p.1.trans p.2).ne')

theorem Active.fraction_mem (a : Active σ y i t) :
    fraction σ y i t ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold fraction
  rcases a with ⟨h,k⟩|⟨h,k⟩
  · have d := sub_pos.mpr (h.trans k)
    exact ⟨div_pos (sub_pos.mpr h) d,(div_lt_one d).mpr (by linarith)⟩
  · have d := sub_neg.mpr (h.trans k)
    exact ⟨div_pos_of_neg_of_neg (sub_neg.mpr k) d,(div_lt_one_of_neg d).mpr (by linarith)⟩

theorem active_coord (ne : y i ≠ y (σ i)) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    Active σ y i (coord σ y i u) := by
  unfold coord
  rcases lt_or_gt_of_ne ne with a|a
  · have p := mul_pos hu.1 (sub_pos.mpr a)
    have q := mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr a)
    left
    constructor <;> linarith
  · have p := mul_pos hu.1 (sub_pos.mpr a)
    have q := mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr a)
    right
    constructor <;> linarith

theorem active_iff_coord (ne : y i ≠ y (σ i)) :
    Active σ y i t ↔ ∃ u ∈ Set.Ioo (0 : ℝ) 1, coord σ y i u = t := by
  refine ⟨fun a => ⟨fraction σ y i t,a.fraction_mem,coord_height ne t⟩,?_⟩
  rintro ⟨u,hu,rfl⟩
  exact active_coord ne hu

theorem hit_iff_coord (r : Regular x y) (s : NoShort σ) :
    Hit σ x y i j t ↔ i ≠ j ∧
      ∃ u ∈ Set.Ioo (0 : ℝ) 1, ∃ v ∈ Set.Ioo (0 : ℝ) 1,
        coord σ y i u = t ∧ coord σ y j v = t ∧ coord σ x i u = coord σ x j v := by
  have ni := r.inj.ne (s.step i)
  have nj := r.inj.ne (s.step j)
  constructor
  · intro H
    refine ⟨H.ne,_,H.first.fraction_mem,_,H.second.fraction_mem,coord_height ni t,
      coord_height nj t,?_⟩
    rw [coord_fraction, coord_fraction, H.equal]
  · rintro ⟨ne,u,hu,v,hv,eu,ev,eq⟩
    refine ⟨ne, (active_iff_coord ni).mpr ⟨u,hu,eu⟩,
      (active_iff_coord nj).mpr ⟨v,hv,ev⟩,?_⟩
    rw [← eu,edgeAt_coord ni,eu,← ev,edgeAt_coord nj,eq]

theorem InteriorsDisjoint.depth (D : InteriorsDisjoint σ x y z) : DepthSeparated σ x y z := by
  intro i j t H e
  refine H.ne (D i j _ H.first.fraction_mem _ H.second.fraction_mem ?_ ?_ ?_)
  · rw [coord_fraction,coord_fraction,H.equal]
  · rw [coord_height H.first.ne,coord_height H.second.ne]
  · rw [coord_fraction,coord_fraction,e]

theorem DepthSeparated.disjoint (D : DepthSeparated σ x y z) (r : Regular x y)
    (s : NoShort σ) : InteriorsDisjoint σ x y z := by
  intro i j u hu v hv hx hy hz
  by_contra ne
  have H : Hit σ x y i j (coord σ y i u) :=
    (hit_iff_coord r s).mpr ⟨ne,u,hu,v,hv,rfl,hy.symm,hx⟩
  apply D _ _ _ H
  rw [edgeAt_coord H.first.ne,hy,edgeAt_coord H.second.ne,hz]

theorem Valid.strictDepth (a : Valid σ x y z e) (D : DepthSeparated σ x y z) :
    StrictDepth σ y z e := by
  intro i j over eq
  have m := a.action
  rw [eq] at m
  cases m with
  | cross _ _ _ H _ iff =>
    have ne := D _ _ _ H
    split
    · exact iff.mp ‹_›
    · exact lt_of_le_of_ne (le_of_not_gt (fun p => ‹over ≠ true› (iff.mpr p))) ne

theorem Trace.strictDepth (a : Trace σ x y z l) (D : InteriorsDisjoint σ x y z) :
    ∀ e ∈ l, StrictDepth σ y z e :=
  fun e he => (a.sound e he).strictDepth D.depth

theorem scan_spatial [Finite V] (r : Regular x y) (s : NoShort σ)
    (D : InteriorsDisjoint σ x y z) :
    ∃ l, Trace σ x y z l ∧ ∀ e ∈ l, StrictDepth σ y z e := by
  obtain ⟨l,T⟩ := scan r s z
  exact ⟨l,T,T.strictDepth D⟩

end LeanK6.Divisibility.LinkPosition
end

