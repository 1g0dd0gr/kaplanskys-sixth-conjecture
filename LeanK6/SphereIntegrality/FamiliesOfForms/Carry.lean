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
public import LeanK6.SphereIntegrality.FamiliesOfForms.FrameTools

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

def carry (D : Data A) (q : F → E) (H : FieldValues F E) (s t : F) (w : FormSpace E) : ℂ :=
  Classical.epsilon (fun a => ∃ (B : D.Frame q) (i : B.ι), s ∈ B.U ∧ t ∈ B.U ∧
    B.w i t = w ∧ a = H s (B.w i s) + (B.f i t-B.f i s))

variable [FiniteDimensional ℂ E]

theorem Frame.carry (m : s ∈ B.U) (n : t ∈ B.U) (H : FieldValues F E) (i : B.ι) :
    D.carry q H s t (B.w i t) = H s (B.w i s) + (B.f i t-B.f i s) := by
  unfold Data.carry
  let P := fun a => ∃ (C : D.Frame q) (j : C.ι), s ∈ C.U ∧ t ∈ C.U ∧
    C.w j t = B.w i t ∧ a = H s (C.w j s) + (C.f j t-C.f j s)
  obtain ⟨C,j,m',n',e,d⟩ := Classical.epsilon_spec (show ∃ a, P a from ⟨_,B,i,m,n,rfl,rfl⟩)
  obtain ⟨l,r⟩ := match_on n' n m' m e
  rw [d,l,← neg_sub (C.f j s),r,neg_sub]

omit [FiniteDimensional ℂ E] in
theorem Frame.bound (m : s ∈ B.U) (n : t ∈ B.U) {M : ℝ}
    (a : ∀ y ∈ segment ℝ s t, ∀ w ∈ A.support (q y), ‖w.comp (fderiv ℂ q y)‖ ≤ M)
    (i : B.ι) : ‖B.f i t - B.f i s‖ ≤ M * ‖t-s‖ :=
  (convex_segment s t).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun _ h => (B.diff i _ (B.cv.segment_subset m n h)).hasFDerivWithinAt)
    (fun y h => a y h _ (Frame.has (B.cv.segment_subset m n h) i))
    (left_mem_segment ..) (right_mem_segment ..)

variable [FiniteDimensional ℂ F]

theorem carry_eq (a : segment ℝ s t ⊆ D.locus q) (h : ∀ y ∈ segment ℝ s t, PotentialAt A q H y)
    {w : FormSpace E} (k : w ∈ A.support (q t)) : D.carry q H s t w = H t w := by
  obtain ⟨C,m,n⟩ := frame_segment a
  obtain ⟨i,rfl⟩ := Frame.index n k
  rw [Frame.carry m n,← Frame.constant_segment m n h,add_sub_cancel]

theorem carry_bound (a : segment ℝ s t ⊆ D.locus q) {w : FormSpace E} (k : w ∈ A.support (q t))
    {L M : ℝ} (l : ∀ w ∈ A.support (q s), ‖H s w‖ ≤ L)
    (b : ∀ y ∈ segment ℝ s t, ∀ w ∈ A.support (q y), ‖w.comp (fderiv ℂ q y)‖ ≤ M) :
    ‖D.carry q H s t w‖ ≤ L + M * ‖t-s‖ := by
  obtain ⟨C,m,n⟩ := frame_segment a
  obtain ⟨i,rfl⟩ := Frame.index n k
  rw [Frame.carry m n]
  exact (norm_add_le _ _).trans (add_le_add (l _ (Frame.has m i)) (Frame.bound m n b i))

theorem carry_join (a : segment ℝ s t ⊆ D.locus q) (j : u ∈ segment ℝ s t)
    (h : ∀ w ∈ A.support (q u), J u w = D.carry q H s u w)
    {w : FormSpace E} (k : w ∈ A.support (q t)) :
    D.carry q H s t w = D.carry q J u t w := by
  obtain ⟨C,m,n⟩ := frame_segment a
  obtain ⟨i,rfl⟩ := Frame.index n k
  have l := C.cv.segment_subset m n j
  rw [Frame.carry m n,Frame.carry l n,h _ (Frame.has l i),Frame.carry m l]
  abel

theorem carry_origin (m : t ∈ D.locus q) (H : FieldValues F E)
    {w : FormSpace E} (k : w ∈ A.support (q t)) : D.carry q H t t w = H t w := by
  obtain ⟨C,a⟩ := frame_at m
  obtain ⟨i,rfl⟩ := Frame.index a k
  rw [Frame.carry a a,sub_self,add_zero]

end Data
end FormFamily

end Tilt
end SphereIntegrality
end
