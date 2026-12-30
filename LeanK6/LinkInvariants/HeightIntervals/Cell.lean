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

public import LeanK6.LinkInvariants.HeightIntervals.Values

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

variable {p q r : MeshState C n} {s : Set (MeshState C n)} {d : FramedLink D}

def above (p : MeshState C n) (i : Vertex C n) : ℝ :=
  yCoord p.1 (cycle C n i) - yCoord p.1 i

def Tilted (p : MeshState C n) := ∀ i, above p i ≠ 0

def Refines (p q : MeshState C n) := ∀ i, above p i ≠ 0 → 0 < above p i * above q i

theorem continuous_above (i : Vertex C n) : Continuous fun p : MeshState C n => above p i := by
  unfold above yCoord
  fun_prop

theorem regular_tilted (hr : xyRegular p.1) (hn : 3 ≤ n) : Tilted p :=
  fun _ => sub_ne_zero.mpr (hr.inj.ne ((cycle_noShort C hn).step _).symm)

theorem Tilted.edges (u : Tilted p) : ∀ c, NoFlat (p.1 c) :=
  fun c k => sub_ne_zero.mp (u (c,k))

theorem above_sum (p q : MeshState C n) (a b : ℝ) (i : Vertex C n) :
    above (a • p + b • q) i = a * above p i + b * above q i := by
  simp [above,yCoord]
  ring

theorem tilted_or_start (h : Refines p q) (tq : Tilted q) (m : r ∈ segment ℝ p q) :
    r = p ∨ Tilted r := by
  obtain ⟨a,b,ha,hb,e,rfl⟩ := m
  rcases hb.eq_or_lt with b0|bp
  · subst b
    rw [add_zero] at e
    simp [e]
  right
  intro i
  rw [above_sum]
  have pos : 0 ≤ above p i * above q i := by
    by_cases ne : above p i = 0
    · simp [ne]
    exact (h i ne).le
  intro he
  have u : 0 < (a * above p i + b * above q i) * above q i := by
    rw [add_mul,mul_assoc,mul_assoc]
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha pos) (mul_pos bp (mul_self_pos.mpr (tq i)))
  simp [he] at u

theorem Refines.from_base (h : Refines p q) (k : Refines p r)
    (flat : ∀ i, above p i = 0 → above q i = 0) : Refines q r := by
  intro i ne
  have n : above p i ≠ 0 := fun e => ne (flat _ e)
  have u := mul_pos (h i n) (k i n)
  rw [mul_mul_mul_comm] at u
  exact (mul_pos_iff_of_pos_left (mul_self_pos.mpr n)).mp u

variable [Finite C]

theorem eventually_refines (p : MeshState C n) : ∀ᶠ q in 𝓝 p, Refines p q := by
  apply eventually_all.mpr
  intro i
  by_cases h : above p i = 0
  · exact Eventually.of_forall fun _ n => (n h).elim
  have f : Continuous (fun q : MeshState C n => above p i * above q i) :=
    continuous_const.mul (continuous_above _)
  exact ((f.tendsto p).eventually (lt_mem_nhds (mul_self_pos.mpr h))).mono fun _ e _ => e

theorem cell (a : Admissible p) :
    ∃ s : Set (MeshState C n), IsOpen s ∧ Convex ℝ s ∧ p ∈ s ∧
      ∀ q ∈ s, Admissible q ∧ Refines p q := by
  let := Fintype.ofFinite C
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp (a.eventually.and (eventually_refines p))
  exact ⟨_,Metric.isOpen_ball,convex_ball p δ,Metric.mem_ball_self hδ,fun _ hq => sub hq⟩

theorem follow (hs : Convex ℝ s) (ha : ∀ q ∈ s, Admissible q) (hp : p ∈ s) (hq : q ∈ s)
    (h : Refines p q) (tq : Tilted q) (e : Reads p col d) : Reads q col d := by
  apply propagate (convex_segment p q (𝕜:=ℝ)).isPreconnected (left_mem_segment ..)
    (right_mem_segment ..) (ha p hp).count _ e
  intro r hr
  rcases tilted_or_start h tq hr with rfl|tr
  · exact ⟨_,e⟩
  exact determined (ha r (hs.segment_subset hp hq hr)) tr.edges col

theorem inherit_read (hs : Convex ℝ s) (ho : IsOpen s) (hp : p ∈ s)
    (ha : ∀ q ∈ s, Admissible q ∧ Refines p q) (hq : q ∈ s)
    (flat : ∀ i, above p i = 0 → above q i = 0) (e : Reads q col d) : Reads p col d := by
  filter_upwards [ho.mem_nhds hp] with r hr reg hn
  have f := (ha q hq).2.from_base (ha r hr).2 flat
  exact (follow hs (fun _ h => (ha _ h).1) hq hr f (regular_tilted reg hn) e).eq reg hn

end LeanK6.Divisibility.Slabs
end

