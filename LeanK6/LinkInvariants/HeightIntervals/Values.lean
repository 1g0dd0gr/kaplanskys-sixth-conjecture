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

public import LeanK6.LinkInvariants.HeightIntervals.Open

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

variable [Finite C] {p q : MeshState C n} {d e : FramedLink D}

def Reads (p : MeshState C n) (col : C → D) (d : FramedLink D) : Prop :=
  ∀ᶠ q in 𝓝 p, ∀ (r : xyRegular q.1) (hn : 3 ≤ n), read q r hn col = d

def Determined (p : MeshState C n) (col : C → D) := ∃ d, Reads p col d

omit [NeZero n] in
theorem regular_dense : Dense {p : MeshState C n | xyRegular p.1} := by
  apply ((dense_xyRegular (C:=C) n).prod (dense_univ (X:=C → Fin n → E3))).mono
  intro p h
  exact h.1

omit [NeZero n] in
theorem regular_near {P : MeshState C n → Prop} (h : ∀ᶠ q in 𝓝 p, P q) :
    ∃ q, P q ∧ xyRegular q.1 :=
  mem_closure_iff_nhds.mp (regular_dense p) _ h

theorem Reads.unique (a : Reads p col d) (b : Reads p col e) (hn : 3 ≤ n) : d = e := by
  obtain ⟨q,⟨h,g⟩,r⟩ := regular_near (Filter.Eventually.and a b)
  exact (h r hn).symm.trans (g r hn)

theorem Reads.eq (a : Reads p col d) (r : xyRegular p.1) (hn : 3 ≤ n) : read p r hn col = d :=
  Filter.Eventually.self_of_nhds a r hn

theorem Reads.near (a : Reads p col d) : ∀ᶠ q in 𝓝 p, Reads q col d :=
  Filter.Eventually.eventually_nhds a

theorem open_reads (d : FramedLink D) (col : C → D) : IsOpen {p : MeshState C n | Reads p col d} :=
  isOpen_iff_mem_nhds.mpr fun _ h => Reads.near h

theorem determined (a : Admissible p) (hf : ∀ c, NoFlat (p.1 c)) (col : C → D) :
    Determined p col := by
  have h := eventually_read a hf col (continuous_fst.tendsto (p,p)) (continuous_snd.tendsto (p,p))
  rw [nhds_prod_eq,eventually_prod_iff] at h
  obtain ⟨u,hu,v,hv,m⟩ := h
  obtain ⟨q,hq,h'⟩ := regular_near hv
  exact ⟨read q h' a.count col,hu.mono fun _ hx r _ => m hx hq r h'⟩

theorem propagate {s : Set (MeshState C n)} (hs : IsPreconnected s)
    (hp : p ∈ s) (hq : q ∈ s) (hn : 3 ≤ n)
    (all : ∀ r ∈ s, Determined r col) (a : Reads p col d) : Reads q col d := by
  let M := {p : MeshState C n | ∃ e, e ≠ d ∧ Reads p col e}
  have op : IsOpen M := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨e,ne,he⟩
    exact he.near.mono fun _ h => ⟨e,ne,h⟩
  suffices incl : s ⊆ {p | Reads p col d} from incl hq
  apply hs.subset_left_of_subset_union (open_reads d col) op _ _ ⟨_,hp,a⟩
  · exact Set.disjoint_left.mpr fun _ h ⟨e,ne,g⟩ => ne (g.unique h hn)
  intro r hr
  obtain ⟨e,he⟩ := all r hr
  by_cases eq : e = d
  · exact Or.inl (eq ▸ he)
  exact Or.inr ⟨e,eq,he⟩

end LeanK6.Divisibility.Slabs
end

