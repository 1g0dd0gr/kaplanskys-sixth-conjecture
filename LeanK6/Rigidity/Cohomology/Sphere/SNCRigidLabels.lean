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

public import LeanK6.Rigidity.Cohomology.Sphere.SNCRigidFramed
public import LeanK6.Rigidity.Cohomology.Sphere.SNCRigidActions
public import LeanK6.Rigidity.Cohomology.Sphere.GaugePositive

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Ordered stems retain the label of a rigid disk. A conjugator's permutation sends the
standard prefix onto the rotating subset.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Rotate
open LeanK6.PeriodMaps.Atlas LeanK6.PeriodMaps.Atlas.PathClasses
open LeanK6.ColoredSpheres.Braid DiskBraids
open LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.Optic
open Set Metric Topology Filter
open scoped unitInterval
set_option maxHeartbeats 1750000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 190000
set_option linter.unusedSectionVars false

variable {m : ℕ}

theorem blockCell_horizontal (m k : ℕ) :
    (blockCell m 0 k).val ∈ Sheet.area (Sheet.horizontal m) := by
  apply Sheet.horizontal_iff.mpr
  intro i j hij
  change (PointCollisions.arc m 0 k Meridian.contact.val i).re <
    (PointCollisions.arc m 0 k Meridian.contact.val j).re
  have hi (i : Fin m) (h : i.val < k) :
      (PointCollisions.arc m 0 k Meridian.contact.val i).re = (i.val:ℝ) := by
    rw [PointCollisions.arc_inner (show PointCollisions.inside 0 k i from ⟨Nat.zero_le _,by simpa using! h⟩),
      contact_val,mul_one]
    simp
  have ho (i : Fin m) (h : k ≤ i.val) :
      (PointCollisions.arc m 0 k Meridian.contact.val i).re = (i.val:ℝ)+2*(m:ℝ) := by
    rw [PointCollisions.arc_right (show 0+k ≤ i.val by simpa using! h)]
    rw [←Complex.ofReal_natCast,←Complex.ofReal_natCast,←Complex.ofReal_ofNat,
      ←Complex.ofReal_mul,←Complex.ofReal_add,Complex.ofReal_re]
  have r : (i.val:ℝ)<j.val := Nat.cast_lt.mpr hij
  by_cases h : j.val < k
  · rw [hi i ((show i.val < j.val from hij).trans h),hi j h]
    exact r
  · rw [ho j (Nat.le_of_not_gt h)]
    by_cases e : i.val < k
    · rw [hi i e]
      linarith [show (0:ℝ) ≤ m by positivity]
    · rw [ho i (Nat.le_of_not_gt e)]
      linarith

def orderedAffineStem {a : ℝ} (ha : 0<a) (b : ℂ) (x : Conf m) :
    Path x (affineMap (a:ℂ) b (Complex.ofReal_ne_zero.mpr ha.ne') x) where
  toFun t := affineConfig (affineFactor a t : ℂ) ((t.val:ℂ)*b)
    (Complex.ofReal_ne_zero.mpr (affineFactor_pos ha t).ne') x
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have h₁ : Continuous (fun t : I => t.val) := continuous_subtypeVal
    have h₂ : Continuous (affineFactor a) :=
      (continuous_const.sub h₁).add (continuous_const.mul h₁)
    exact (((Complex.continuous_ofReal.comp h₁).mul continuous_const).add
      ((Complex.continuous_ofReal.comp h₂).mul continuous_const) :
      Continuous (fun t : I => (t.val:ℂ)*b+(affineFactor a t:ℂ)*x.val i))
  source' := by
    apply Subtype.ext
    funext i
    change (Complex.ofReal ((0:I):ℝ))*b+(affineFactor a 0:ℂ)*x.val i=x.val i
    simp [affineFactor]
  target' := by
    apply Subtype.ext
    funext i
    change (Complex.ofReal ((1:I):ℝ))*b+(affineFactor a 1:ℂ)*x.val i=b+(a:ℂ)*x.val i
    simp [affineFactor]

abbrev readOrdered {x y : Conf m} (p : Path x y) : Disk m :=
  (Sheet.atlas m).T (p.map (full m).cont)

theorem readOrdered_trans {x y z : Conf m} (p : Path x y) (q : Path y z) :
    readOrdered (p.trans q) = readOrdered p * readOrdered q := by
  rw [show readOrdered (p.trans q) = (Sheet.atlas m).T ((p.trans q).map (full m).cont) from rfl,
    Path.map_trans, Charts.read_trans]

theorem readOrdered_symm {x y : Conf m} (p : Path x y) :
    readOrdered p.symm = (readOrdered p)⁻¹ := by
  rw [show readOrdered p.symm = (Sheet.atlas m).T (p.symm.map (full m).cont) from rfl,
    ← Path.map_symm,Charts.read_symm]

theorem readOrdered_permute (perm : Perm m) {x y : Conf m} (p : Path x y) :
    readOrdered (p.map (permute perm).continuous) = readOrdered p :=
  PointCollisions.same_transport _ _ fun t => q_permute perm (p t)

theorem rigid_relocate_path (S : Finset (Fin m)) (c : ℂ) {r : ℝ}
    {x y : Cell (regions S c r)} (a : Path x y) :
    readOrdered (rigid S c x) = readOrdered (a.map continuous_subtypeVal) *
      readOrdered (rigid S c y) * (readOrdered (a.map continuous_subtypeVal))⁻¹ := by
  let H := moveConfig S c a
  let D := Sheet.atlas m
  have e := Geo.moving_holonomy H D 1 (PathClasses.loop positiveCircle)
  change (D.T (positiveCircle.map (toPoints S c x).continuous))⁻¹ =
    D.T (Geo.movingStem H 1) * (D.T (positiveCircle.map (toPoints S c y).continuous))⁻¹ *
      (D.T (Geo.movingStem H 1))⁻¹ at e
  have sx : D.T (positiveCircle.map (toPoints S c x).continuous) =
      readOrdered (rigid S c x) := PointCollisions.same_transport _ _ (fun _ => rfl)
  have sy : D.T (positiveCircle.map (toPoints S c y).continuous) =
      readOrdered (rigid S c y) := PointCollisions.same_transport _ _ (fun _ => rfl)
  have sa : D.T (Geo.movingStem H 1) = readOrdered (a.map continuous_subtypeVal) := by
    apply PointCollisions.same_transport
    intro t
    exact congrArg q (rotated_one S c (a t))
  rw [sx,sy,sa] at e
  simpa only [mul_inv_rev,inv_inv,mul_assoc] using! congrArg Inv.inv e

theorem affine_relocate_path {a : ℝ} (ha : 0<a) (b : ℂ) {x : Conf m} (p : Path x x) :
    readOrdered (p.map (affineMap (a:ℂ) b (Complex.ofReal_ne_zero.mpr ha.ne')).continuous) =
      (readOrdered (orderedAffineStem ha b x))⁻¹ * readOrdered p *
        readOrdered (orderedAffineStem ha b x) := by
  let H := affineHom (m:=m) ha b
  let D := Sheet.atlas m
  let p' := p.map (affineMap (a:ℂ) b (Complex.ofReal_ne_zero.mpr ha.ne')).continuous
  have h := Geo.moving_holonomy H D x (PathClasses.loop p)
  change (readOrdered p)⁻¹ = D.T (Geo.movingStem H x) * (readOrdered p')⁻¹ *
    (D.T (Geo.movingStem H x))⁻¹ at h
  have s : D.T (Geo.movingStem H x) = readOrdered (orderedAffineStem ha b x) :=
    PointCollisions.same_transport _ _ (fun _ => rfl)
  rw [s] at h
  have h' : readOrdered p = readOrdered (orderedAffineStem ha b x) * readOrdered p' *
      (readOrdered (orderedAffineStem ha b x))⁻¹ := by
    simpa only [mul_inv_rev,inv_inv,mul_assoc] using! congrArg Inv.inv h
  change readOrdered p' = _
  rw [h']
  group

theorem readOrdered_positions {perm : Perm m} (p : Path (origin m) (permute perm (origin m))) :
    positions m (readOrdered p) = perm⁻¹ := by
  let P : Path (q (origin m)) (q (origin m)) :=
    (p.map (full m).cont).cast rfl (q_permute perm (origin m)).symm
  have h : (full m).track (origin m) (loop P) = perm :=
    ((full m).track_iff (origin m) P perm).mpr ⟨p,fun _ => rfl⟩
  rw [←Sheet.read_track,Sheet.read,Charts.holonomy_loop] at h
  have e : (Sheet.atlas m).T P = readOrdered p :=
    PointCollisions.same_transport _ _ (fun _ => rfl)
  rw [e,map_inv] at h
  exact inv_eq_iff_eq_inv.mp h

end LeanK6.PeriodMaps.Sphere.Geo.Rotate
end

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Rotate
open LeanK6.PeriodMaps.Atlas LeanK6.PeriodMaps.Atlas.PathClasses
open LeanK6.ColoredSpheres.Braid DiskBraids
open LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.Optic
open LeanK6.PeriodMaps.Sphere.ColoredDisk
open Set Metric Topology Filter
open scoped unitInterval
set_option maxHeartbeats 1750000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 190000
set_option linter.unusedSectionVars false

variable {m : ℕ} (S : Finset (Fin m)) (c : ℂ) {r : ℝ} (hr : 0<r)
  (x : Cell (regions S c r)) (stem : Path (origin m) x.val)
include hr

/-- The conjugator is read on a path whose ordered lift ends at an
explicit permutation of the initial configuration. -/
theorem rigid_conjugator :
    ∃ g : Disk m,
      (∀ i : Fin m, i ∈ blockSet m 0 S.card ↔ positions m g i ∈ S) ∧
      readOrdered stem * readOrdered (rigid S c x) * (readOrdered stem)⁻¹ =
        g * twist m 0 S.card * g⁻¹ := by
  obtain ⟨perm,hperm⟩ := prefix_permutation S
  let B := blockSet m 0 S.card
  let R := blockRadius m
  have hR : 0 < R := blockRadius_pos m
  let y : Cell (regions B 0 R) := blockCell m 0 S.card
  let x' : Cell (regions S c r) := affineCell perm hperm hr hR c y
  obtain ⟨s⟩ := regions_joined S c hr x x'
  let a := r/R
  have ha : 0<a := div_pos hr hR
  let pu := (rigid B 0 y).map (permute perm).continuous
  let e := affineMap (m:=m) (a:ℂ) c (Complex.ofReal_ne_zero.mpr ha.ne')
  let τ : Path (permute perm y.val) x'.val := orderedAffineStem ha c (permute perm y.val)
  let κ : Path (permute perm y.val) (permute perm (origin m)) :=
    (Sheet.start (blockCell_horizontal m S.card)).symm.map (permute perm).continuous
  let L : Path (origin m) (permute perm (origin m)) :=
    (((stem.trans (s.map continuous_subtypeVal)).trans τ.symm).trans κ)
  have hL : readOrdered L =
      (readOrdered stem * readOrdered (s.map continuous_subtypeVal)) * (readOrdered τ)⁻¹ := by
    have hk : readOrdered κ = 1 := by
      rw [show readOrdered κ =
        readOrdered ((Sheet.start (blockCell_horizontal m S.card)).symm.map (permute perm).continuous)
        from rfl,readOrdered_permute,readOrdered_symm]
      simpa only [inv_one] using! congrArg Inv.inv (LeanK6.PeriodMaps.HarmonicDifferentials.Pluri.Pentagon.Axis.positive_trivial
        (blockCell_horizontal m S.card))
    change readOrdered (((stem.trans (s.map continuous_subtypeVal)).trans τ.symm).trans κ) = _
    rw [readOrdered_trans,readOrdered_trans,readOrdered_trans,readOrdered_symm,hk,mul_one]
  have h_scale : readOrdered (rigid S c x') = readOrdered (pu.map e.continuous) := by
    apply PointCollisions.same_transport
    intro t
    apply congrArg q
    apply Subtype.ext
    funext i
    exact affine_rigid_position perm hperm hr hR c y t i
  have hf : 0+S.card ≤ m := by simpa only [zero_add,Fintype.card_fin] using! S.card_le_univ
  have hstd : readOrdered (rigid B 0 y) = twist m 0 S.card := block_rotation hf
  have h_affine : readOrdered (pu.map e.continuous) =
      (readOrdered τ)⁻¹ * readOrdered pu * readOrdered τ := affine_relocate_path ha c pu
  have h_perm : readOrdered pu = readOrdered (rigid B 0 y) := readOrdered_permute perm _
  refine ⟨readOrdered L, ?_, ?_⟩
  · intro i
    rw [readOrdered_positions]
    show i∈B ↔ perm.symm i∈S
    simpa only [Equiv.apply_symm_apply] using! (hperm (perm.symm i)).symm
  · rw [rigid_relocate_path S c s,h_scale,h_affine,h_perm,hstd,hL]
    group

theorem rigid_artin_tracked :
    ∃ g : Disk m,
      (∀ i : Fin m, i ∈ blockSet m 0 S.card ↔ positions m g i ∈ S) ∧
      (identification m).e
        (PointCollisions.around (stem.map (full m).cont) ((rigid S c x).map (full m).cont)) =
        g * (twist m 0 S.card)⁻¹ * g⁻¹ := by
  obtain ⟨g,lab,read⟩ := rigid_conjugator S c hr x stem
  refine ⟨g,lab,?_⟩
  change (Sheet.atlas m).holonomy (q (origin m))
    (PointCollisions.around (stem.map (full m).cont) ((rigid S c x).map (full m).cont)) = _
  rw [PointCollisions.around,Charts.stem_holonomy,Charts.holonomy_loop]
  simpa only [mul_inv_rev,inv_inv,mul_assoc] using! congrArg Inv.inv read

theorem rigid_artin_negative_tracked :
    ∃ g : Disk m,
      (∀ i : Fin m, i ∈ blockSet m 0 S.card ↔ positions m g i ∈ S) ∧
      (identification m).e
        (PointCollisions.around (stem.map (full m).cont) ((rigid S c x).symm.map (full m).cont)) =
        g * twist m 0 S.card * g⁻¹ := by
  obtain ⟨g,lab,read⟩ := rigid_conjugator S c hr x stem
  refine ⟨g,lab,?_⟩
  change (Sheet.atlas m).holonomy (q (origin m))
    (PointCollisions.around (stem.map (full m).cont) ((rigid S c x).symm.map (full m).cont)) = _
  rw [PointCollisions.around,Charts.stem_holonomy,Charts.holonomy_loop,←Path.map_symm,
    Charts.read_symm,inv_inv]
  exact read

omit hr
variable {α : Type*} (w : List α) (S' : Finset (Fin w.length)) (c' : ℂ) {r' : ℝ}
    (hr' : 0<r') (y : Cell (regions S' c' r')) (f : FramedLifts.Frames w.length)
    (a : Path (FramedLifts.startPoint w.length) (y.val,f))
include hr'

theorem rigid_framed_tracked :
    ∃ g : Disk w.length,
      (∀ i : Fin w.length, i ∈ blockSet w.length 0 S'.card ↔ positions w.length g i ∈ S') ∧
      (FramedLifts.forget w (FramedLifts.rigidLoop w S' c' y f
        (a.map (FramedLifts.deck w).cont))).val =
        g * (twist w.length 0 S'.card)⁻¹ * g⁻¹ := by
  let p : Path (origin w.length) y.val := a.map continuous_fst
  obtain ⟨g,lab,read⟩ := rigid_conjugator S' c' hr' y p
  refine ⟨g,lab,?_⟩
  rw [FramedLifts.rigidLoop,FramedLifts.forget_atLoop,rigidFramed_points,PointCollisions.around_read]
  simpa only [mul_inv_rev,inv_inv,mul_assoc] using! congrArg Inv.inv read

end LeanK6.PeriodMaps.Sphere.Geo.Rotate
end
