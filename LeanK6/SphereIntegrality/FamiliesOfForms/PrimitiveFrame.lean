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
public import LeanK6.SphereIntegrality.FamiliesOfForms.ClosedSheet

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

abbrev FieldValues (F E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] := F → FormSpace E → ℂ

def PotentialAt (A : FormFamily E) (q : F → E) (H : FieldValues F E) (s : F) : Prop :=
  ∀ a : F → FormSpace E, ContinuousAt a s → (∀ᶠ y in 𝓝 s, a y ∈ A.support (q y)) →
    HasFDerivAt (fun y => H y (a y)) ((a s).comp (fderiv ℂ q s)) s

theorem PotentialAt.congr {H J : FieldValues F E} (a : PotentialAt A q H s)
    (b : ∀ᶠ y in 𝓝 s, ∀ w ∈ A.support (q y), J y w = H y w) : PotentialAt A q J s := by
  intro w c t
  exact (a w c t).congr_of_eventuallyEq ((b.and t).mono fun _ h => h.1 _ h.2)

theorem equal_change {f g : F → ℂ} {ω : F → FormSpace F}
    (k : Convex ℝ V) (a : ∀ y ∈ V, HasFDerivAt f (ω y) y)
    (b : ∀ y ∈ V, HasFDerivAt g (ω y) y) (m : s ∈ V) (n : t ∈ V) :
    f t - f s = g t - g s := by
  have c (z) (h : z ∈ V) : HasFDerivAt (f-g) (0 : FormSpace F) z := by
    simpa only [sub_self] using (a z h).sub (b z h)
  have e := k.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z h => (c z h).hasFDerivWithinAt) (C := 0) (by simp) m n
  rw [zero_mul] at e
  have l := norm_eq_zero.mp (le_antisymm e (norm_nonneg _))
  simp only [Pi.sub_apply] at l
  rw [← sub_eq_zero,sub_sub_sub_comm]
  exact l

theorem equal_change_near {f g : F → ℂ} {ω : F → FormSpace F}
    (a : ∀ᶠ y in 𝓝 s, HasFDerivAt f (ω y) y) (b : ∀ᶠ y in 𝓝 s, HasFDerivAt g (ω y) y) :
    ∀ᶠ y in 𝓝 s, f y - g y = f s - g s := by
  obtain ⟨R,p,h⟩ := Metric.eventually_nhds_iff_ball.mp (a.and b)
  filter_upwards [ball_mem_nhds s p] with y m
  have u := equal_change (convex_ball _ _) (fun _ t => (h _ t).1)
    (fun _ t => (h _ t).2) (mem_ball_self p) m
  rw [← sub_eq_zero,sub_sub_sub_comm,sub_eq_zero]
  exact u

namespace Data

def locus (D : Data A) (q : F → E) := {s | q s ∈ D.good ∧ Hol q s}

theorem open_locus (D : Data A) (q : F → E) : IsOpen (D.locus q) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨a,b⟩
  exact (b.cont.eventually (D.open_good.eventually_mem a)).and b.near

structure Frame (D : Data A) (q : F → E) where
  U : Set F
  op : IsOpen U
  cv : Convex ℝ U
  sub : U ⊆ D.locus q
  ι : Type
  [fin : Fintype ι]
  w : ι → F → FormSpace E
  f : ι → F → ℂ
  lab : Labelling (A.support ∘ q) U ι w
  diff : ∀ i, ∀ y ∈ U, HasFDerivAt (f i) ((w i y).comp (fderiv ℂ q y)) y

attribute [instance] Frame.fin

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ F] in
theorem split (m : s ∈ D.locus q) : Branches (A.support ∘ q) s :=
  (branches m.1).comp m.2

theorem frame_of_convex (o : IsOpen V) (k : Convex ℝ V) (h : V ⊆ D.locus q) (m : s ∈ V) :
    ∃ B : D.Frame q, B.U = V := by
  obtain ⟨w,l,_⟩ := Branches.label_on (fun _ a => split (h a)) o k m
  choose f c using fun i => integrate o k (fun _ a => (h a).1) (fun _ a => (h a).2) (l.cont i)
    (fun _ a => l.has i a)
  exact ⟨⟨V,o,k,h,_,w,f,l,c⟩,rfl⟩


theorem segment_compact {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (a b : Y) :
    IsCompact (segment ℝ a b) := by
  rw [segment_eq_image']
  exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))

theorem segment_tube {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {W : Set Y} {a b : Y} (o : IsOpen W) (m : segment ℝ a b ⊆ W) :
    ∃ L : Set Y, IsOpen L ∧ Convex ℝ L ∧ L ⊆ W ∧ a ∈ L ∧ b ∈ L := by
  obtain ⟨r,p,h⟩ := (segment_compact a b).exists_thickening_subset_open o m
  have k := self_subset_thickening p (segment ℝ a b)
  exact ⟨thickening r (segment ℝ a b),isOpen_thickening,
    (convex_segment a b).thickening r,h,k (left_mem_segment ℝ a b),k (right_mem_segment ℝ a b)⟩

theorem frame_segment (a : segment ℝ s t ⊆ D.locus q) : ∃ B : D.Frame q, s ∈ B.U ∧ t ∈ B.U := by
  obtain ⟨L,o,k,m,u,v⟩ := segment_tube (D.open_locus q) a
  obtain ⟨B,b⟩ := frame_of_convex o k m u
  exact ⟨B,by rw [b]; exact ⟨u,v⟩⟩

theorem frame_at (m : s ∈ D.locus q) : ∃ B : D.Frame q, s ∈ B.U := by
  obtain ⟨B,h,_⟩ := frame_segment (s := s) (t := s) (D := D) (q := q) (by simpa)
  exact ⟨B,h⟩

end Data
end FormFamily

end Tilt
end SphereIntegrality
end
