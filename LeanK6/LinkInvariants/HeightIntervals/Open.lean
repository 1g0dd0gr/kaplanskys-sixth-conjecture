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

public import LeanK6.LinkInvariants.HeightIntervals.OpenEdges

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

open LeanK6.Statements.Links LinkApprox Spatial Framing FramingMotion
variable {C : Type*} {n : ℕ} [NeZero n]
variable {B B' W W' U F : C → Fin n → E3}
    {i j k l : Vertex C n} {D : Type} {col : C → D}

variable {p : MeshState C n}

theorem to_right (B : C → Fin n → E3) (i : Vertex C n) :
    point B i 1 = point B (cycle C n i) 0 := by
  cases i
  simp [point]

theorem right_open (B : C → Fin n → E3) (i : Vertex C n) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ j, (j = i ∨ j = cycle C n i) ∧ ∃ r ∈ Ico (0 : ℝ) 1, point B i t = point B j r := by
  rcases ht.2.eq_or_lt with e|e
  · subst t
    exact ⟨_,Or.inr rfl,0,left_mem_Ico.mpr one_pos,to_right _ _⟩
  exact ⟨_,.inl rfl,t,⟨ht.1,e⟩,rfl⟩

theorem apart_of_embedded (em : Embedded fun c => polygonFin (B c)) (i j : Vertex C n) :
    Apart B i j := by
  intro a b c t ht u hu e
  obtain ⟨k,hk,s,hs,h⟩ := right_open B i ht
  obtain ⟨l,hl,v,hv,g⟩ := right_open B j hu
  obtain ⟨e₁,e₂,_⟩ := polygonFin_edge_injective em hs hv (h.symm.trans (e.trans g))
  have q : k = l := Prod.ext e₁ e₂
  rcases hk with rfl|rfl <;> rcases hl with rfl|rfl
  · exact a q
  · exact c q.symm
  · exact b q
  exact a ((cycle C n).injective q)

theorem eventually_apart (h : Apart B i j) :
    ∀ᶠ W in 𝓝 B, Apart W i j := by
  by_cases e : i ≠ j ∧ cycle C n i ≠ j ∧ cycle C n j ≠ i
  · let P (W : C → Fin n → E3) (tu : ℝ × ℝ) := point W i tu.1 ≠ point W j tu.2
    have r : ∀ᶠ W in 𝓝 B, ∀ tu ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, P W tu := by
      apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      intro tu htu
      have f : IsOpen {q : (C → Fin n → E3) × (ℝ × ℝ) | P q.1 q.2} := by
        unfold P point blend
        apply isOpen_ne_fun <;> fun_prop
      exact f.mem_nhds (h e.1 e.2.1 e.2.2 _ htu.1 _ htu.2)
    exact r.mono fun _ hr _ _ _ t ht u hu => hr (t,u) ⟨ht,hu⟩
  exact Eventually.of_forall fun _ a b c => (e ⟨a,b,c⟩).elim

variable [Finite C]

theorem Admissible.eventually (h : Admissible p) : ∀ᶠ q in 𝓝 p, Admissible q := by
  have a : ∀ᶠ q in 𝓝 p, Transverse q := by
    apply eventually_all.mpr
    intro c
    have v : Continuous (fun q : MeshState C n => (q.1 c,q.2 c)) := by fun_prop
    exact (v.tendsto _).eventually (eventually_transverse (h.framed c))
  have b : ∀ᶠ q in 𝓝 p, ∀ i j, Apart q.1 i j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    exact (continuous_fst.tendsto p).eventually (eventually_apart (apart_of_embedded h.embedded i j))
  exact (a.and b).mono fun q u => ⟨h.count,from_apart u.1 u.2,u.1⟩

theorem open_admissible : IsOpen {p : MeshState C n | Admissible p} :=
  isOpen_iff_mem_nhds.mpr fun _ a => Admissible.eventually a

end LeanK6.Divisibility.Slabs
end

