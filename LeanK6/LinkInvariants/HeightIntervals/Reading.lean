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

public import LeanK6.LinkInvariants.HeightIntervals.Allocate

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

abbrev MeshState (C : Type*) (n : ℕ) := (C → Fin n → E3) × (C → Fin n → E3)

def countTurns (B W : C → Fin n → E3) (c : C) : ℤ :=
  correction (roundedDirection (B c)) (roundedField (W c))

structure Admissible (p : MeshState C n) : Prop where
  count : 3 ≤ n
  embedded : Embedded fun c => polygonFin (p.1 c)
  framed : ∀ c t, LinearIndependent ℝ ![roundedDirection (p.1 c) t,roundedField (p.2 c) t]

theorem offset_balance (hn : 3 ≤ n) (hf : ∀ c, localCorrection F B W c = localCorrection F B' W' c) :
    ∃ A, ∀ v, Balance (cycle C n) (yCoord F)
      (offsets n (countTurns B W)) (offsets n (countTurns B' W')) A
      (shift (cycle C n) (yCoord F) (zCoord F) (xCoord B) (yCoord B) (xCoord B') (yCoord B')) v := by
  apply allocate hn
  intro c
  rw [offsets_sum,offsets_sum]
  simp only [shift,Finset.sum_sub_distrib,countTurns]
  have e := hf c
  unfold localCorrection at e
  omega

variable [Finite C] {p p' : MeshState C n}

def raw (p : MeshState C n) (r : xyRegular p.1) (hn : 3 ≤ n) (col : C → D) :=
  correctedDiagram r (cycle_noShort C hn) (zCoord p.1) (along_cycle n col)
    (offsets n (countTurns p.1 p.2))

def read (p : MeshState C n) (r : xyRegular p.1) (hn : 3 ≤ n) (col : C → D) : FramedLink D :=
  Quot.mk Isotopic (raw p r hn col)

theorem read_eq (b : Polygon p.1) (col : C → D) :
    read p b.regular b.count col = b.link col (countTurns p.1 p.2) := rfl

variable {I : Type*} {l₀ : Filter I} {P Q : I → MeshState C n}

theorem eventually_numbers (a : Admissible p) (hf : ∀ c, NoFlat (p.1 c))
    (h : Tendsto P l₀ (𝓝 p)) (h' : Tendsto Q l₀ (𝓝 p)) :
    ∀ᶠ i in l₀, xyRegular (P i).1 → xyRegular (Q i).1 → ∀ c,
      localCorrection p.1 (P i).1 (P i).2 c = localCorrection p.1 (Q i).1 (Q i).2 c := by
  let := Fintype.ofFinite C
  obtain ⟨δ,hδ,K,hK⟩ := local_offsets hf a.framed
  have H (P : I → MeshState C n) (h : Tendsto P l₀ (𝓝 p)) :
      ∀ᶠ i in l₀, xyRegular (P i).1 → ∀ c, K c = localCorrection p.1 (P i).1 (P i).2 c := by
    filter_upwards [Metric.tendsto_nhds.mp h.fst_nhds δ hδ,
      Metric.tendsto_nhds.mp h.snd_nhds δ hδ] with i u v r c
    refine (localOffsets_sum_iff K c).mp (hK _ _ ?_ ?_ c (r.projected a.count c))
    · exact fun c => (dist_pi_lt_iff hδ).mp ((dist_pi_lt_iff hδ).mp u c)
    exact fun c => (dist_pi_lt_iff hδ).mp ((dist_pi_lt_iff hδ).mp v c)
  filter_upwards [H P h,H Q h'] with i u v r r' c
  exact (u r c).symm.trans (v r' c)

omit [Finite C] [NeZero n] in
theorem coord_tendsto (h : Tendsto P l₀ (𝓝 p)) (k : Fin 3) :
    Tendsto (fun i (j : Vertex C n) => (P i).1 j.1 j.2 k) l₀ (𝓝 (fun j => p.1 j.1 j.2 k)) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  exact ((PiLp.continuous_apply _ _ k).tendsto _).comp
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h.fst_nhds j.1) j.2)

theorem eventually_read (a : Admissible p) (hf : ∀ c, NoFlat (p.1 c)) (col : C → D)
    (h : Tendsto P l₀ (𝓝 p)) (h' : Tendsto Q l₀ (𝓝 p)) :
    ∀ᶠ i in l₀, ∀ (r : xyRegular (P i).1) (r' : xyRegular (Q i).1),
      read (P i) r a.count col = read (Q i) r' a.count col := by
  have e := eventually_isotopic (centered a.count hf a.embedded)
    (coord_tendsto h 0) (coord_tendsto h 1) (coord_tendsto h 2)
    (coord_tendsto h' 0) (coord_tendsto h' 1) (coord_tendsto h' 2) (along_cycle n col)
  filter_upwards [e,eventually_numbers a hf h h'] with i H K r r'
  exact Quot.sound (H r r' _ _ (offset_balance a.count (K r r')))

end LeanK6.Divisibility.Slabs
end

