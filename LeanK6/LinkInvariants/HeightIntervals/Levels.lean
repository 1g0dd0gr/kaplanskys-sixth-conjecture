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

public import LeanK6.LinkInvariants.GeneralPosition.LocalConstancy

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

def Touches (σ : Equiv.Perm V) (y : V → ℝ) (h : ℝ) (i : V) : Prop :=
  (y i ≤ h ∧ h ≤ y (σ i)) ∨ (y (σ i) ≤ h ∧ h ≤ y i)

def EndsAt (σ : Equiv.Perm V) (v i : V) := σ i = v ∨ i = v

structure Heights (σ : Equiv.Perm V) (y : V → ℝ) : Prop where
  edge : ∀ i, y i ≠ y (σ i)

def Separated (σ : Equiv.Perm V) (x y z : V → ℝ) : Prop :=
  ∀ (h : ℝ) {i j : V}, Touches σ y h i → Touches σ y h j →
    edgeAt σ x y i h = edgeAt σ x y j h → edgeAt σ z y i h = edgeAt σ z y j h → i ≠ j →
    ∃ v, y v = h ∧ Incident σ v i j

theorem active_closed (a : Active σ y i h) : Touches σ y h i := by
  rcases a with ⟨l,r⟩|⟨l,r⟩
  · exact .inl ⟨l.le,r.le⟩
  exact .inr ⟨l.le,r.le⟩

theorem Touches.cases (u : Touches σ y h i) :
    Active σ y i h ∨ y i = h ∨ y (σ i) = h := by
  by_cases a : y i = h
  · exact .inr (.inl a)
  by_cases b : y (σ i) = h
  · exact .inr (.inr b)
  exact .inl (u.imp (fun e => ⟨e.1.lt_of_ne a,e.2.lt_of_ne (Ne.symm b)⟩)
    (fun e => ⟨e.1.lt_of_ne b,e.2.lt_of_ne (Ne.symm a)⟩))

theorem end_touches (e : EndsAt σ v i) : Touches σ y (y v) i := by
  rcases e with rfl|rfl
  · exact (le_total (y i) (y (σ i))).imp (fun l => ⟨l,le_rfl⟩) (fun l => ⟨le_rfl,l⟩)
  exact (le_total (y i) (y (σ i))).imp (fun l => ⟨le_rfl,l⟩) (fun l => ⟨l,le_rfl⟩)

theorem end_edge (e : EndsAt σ v i) (hy : Heights σ y) (x : V → ℝ) :
    edgeAt σ x y i (y v) = x v := by
  rcases e with rfl|rfl
  · exact xAt_second x y _ _ (hy.edge i)
  simp [edgeAt,xAt]

theorem from_ends (a : EndsAt σ v i) (b : EndsAt σ v j) (ne : i ≠ j) : Incident σ v i j := by
  rcases a with h|h <;> rcases b with k|k
  · exact (ne (σ.injective (h.trans k.symm))).elim
  · exact .inl ⟨σ.eq_symm_apply.mpr h,k⟩
  · exact .inr ⟨h,σ.eq_symm_apply.mpr k⟩
  exact (ne (h.trans k.symm)).elim

theorem Separated.depth (s : Separated σ x y z) : DepthSeparated σ x y z := by
  intro i j t hit e
  obtain ⟨v,rfl,hv⟩ := s t (active_closed hit.first) (active_closed hit.second) hit.equal e hit.ne
  exact (hv.endAt y).not_active hit.first

theorem Heights.of_regular (r : Regular x y) (s : NoShort σ) : Heights σ y :=
  ⟨fun i => r.inj.ne (s.step i)⟩


theorem separated_of_regular (r : Regular x y) (s : NoShort σ) (u : InteriorsDisjoint σ x y z) :
    Separated σ x y z := by
  intro h i j hi hj ex ez ne
  have endcase : ∀ {i j : V}, Touches σ y h j → EndAt σ y i h →
      edgeAt σ x y i h = edgeAt σ x y j h → i ≠ j →
      ∃ v, y v = h ∧ Incident σ v i j := by
    intro i j tj ei he nij
    have ev : ∃ v, y v = h ∧ EndsAt σ v i :=
      ei.elim (fun e => ⟨i,e,.inr rfl⟩) (fun e => ⟨σ i,e,.inl rfl⟩)
    obtain ⟨v,rfl,e⟩ := ev
    rw [r.edgeAt_end s e] at he
    rcases tj.cases with a|u|u
    · exact (r.no_vertex s a he.symm).elim
    · exact ⟨_,rfl,from_ends e (.inr (r.inj u)) nij⟩
    · exact ⟨_,rfl,from_ends e (.inl (r.inj u)) nij⟩
  rcases hi.cases with p|p
  · rcases hj.cases with q|q
    · exact (u.depth _ _ _ ⟨ne,p,q,ex⟩ ez).elim
    obtain ⟨v,hv,w⟩ := endcase hi q ex.symm ne.symm
    exact ⟨v,hv,w.symm⟩
  exact endcase hj p ex ne

end LeanK6.Divisibility.Slabs
end

