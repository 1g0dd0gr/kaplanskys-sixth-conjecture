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
public import LeanK6.SphereIntegrality.FamiliesOfForms.VerticalLine

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open Metric Set Module ComplexAnalysis
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace FormFamily
variable {A : FormFamily E} {x y p : E}

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {D : Data A} {q : F → E} {s t u : F} {V : Set F}

namespace Data
variable {H J : FieldValues F E} {B : D.Frame q}

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

def compare (A : FormFamily E) (q : F → E) (H J : FieldValues F E)
    (P : ℂ → Prop) (s : F) := ∀ w ∈ A.support (q s), P (H s w - J s w)

theorem compare_near (m : s ∈ D.locus q)
    (u : ∀ᶠ y in 𝓝 s, PotentialAt A q H y) (v : ∀ᶠ y in 𝓝 s, PotentialAt A q J y)
    (P : ℂ → Prop) : ∀ᶠ y in 𝓝 s, compare A q H J P y = compare A q H J P s := by
  obtain ⟨B,l⟩ := frame_at m
  filter_upwards [B.op.eventually_mem l,eventually_all.mpr (Frame.constant l u),
    eventually_all.mpr (Frame.constant l v)] with y h a b
  have d (i : B.ι) : H y (B.w i y)-J y (B.w i y) = H s (B.w i s)-J s (B.w i s) := by
    linear_combination a i - b i
  apply propext
  constructor
  · intro k w t
    obtain ⟨i,rfl⟩ := Frame.index l t
    rw [← d]
    exact k _ (Frame.has h i)
  intro k w t
  obtain ⟨i,rfl⟩ := Frame.index h t
  rw [d]
  exact k _ (Frame.has l i)

namespace Cylinder
variable {Z : D.Cylinder p} {R : Axes} {a b c : ℝ}

omit [FiniteDimensional ℂ E] in
theorem neg_height (Z : D.Cylinder p) : |-(2*Z.r)| = 2*Z.r := by
  rw [abs_neg,abs_of_pos Z.pos]

omit [FiniteDimensional ℂ E] in
theorem height (Z : D.Cylinder p) : |2*Z.r| = 2*Z.r := abs_of_pos Z.pos

theorem side_near (m : Z.reaches R b (R.mark x a c)) (h : x ∈ ball p Z.δ)
    (u : |a| ≤ 2*Z.r) (v : |b| = 2*Z.r) :
    ∀ᶠ y in 𝓝 (R.mark x a c), PotentialAt A Z.q (Z.side R b) y := by
  have d : ∀ᶠ y in 𝓝 (R.project b (R.mark x a c)), PotentialAt A Z.q Z.H y := by
    rw [R.proj_mark]
    exact (rim_endpoint h R u v).1.mono fun _ k => k.2
  filter_upwards [open_reaches m,(R.proj_cont b).continuousAt.eventually d.eventually_nhds]
    with y r n using extend_at r (R.proj_cont b).continuousAt n

theorem agrees_near (m : Z.crosses R x a) (h : x ∈ ball p Z.δ)
    (u : |a| ≤ 2*Z.r) (P : ℂ → Prop) :
    ∀ᶠ y in 𝓝 (R.mark x a 0), compare A Z.q (Z.side R (2*Z.r)) (Z.side R (-(2*Z.r))) P y =
      Z.agrees R x a P := by
  have b : |(0:ℝ)| ≤ 2*Z.r := by rw [abs_zero]; exact Z.pos.le
  have d := top_bottom m Z.height b
  exact compare_near (d (right_mem_segment ..)) (side_near d h u Z.height)
    (side_near (top_bottom m Z.neg_height b) h u Z.neg_height) P

theorem side_match (m : Z.crosses R x a) (h : Z.clear R x a) (v : |c| ≤ 2*Z.r)
    {w : FormSpace E} (k : w ∈ A.support (Z.q (R.mark x a c))) :
    Z.side R (2*Z.r) (R.mark x a c) w = Z.side R (-(2*Z.r)) (R.mark x a c) w := by
  obtain ⟨B,l,t⟩ := frame_segment m
  have u := B.cv.segment_subset l t
  have n := u (R.along (x := x) (a := a) (Z.in_column.mpr v))
  have o := u (R.along (x := x) (a := a) (Z.in_column (b := 0) |>.mpr (by
    rw [abs_zero]; exact Z.pos.le)))
  obtain ⟨i,rfl⟩ := Frame.index n k
  have d := h _ (Frame.has o i)
  simp only [side,extend,R.proj_mark,Frame.carry l o,Frame.carry t o,
    Frame.carry l n,Frame.carry t n] at d ⊢
  linear_combination d

end Cylinder
end Data
end FormFamily

end Tilt
end SphereIntegrality
end
