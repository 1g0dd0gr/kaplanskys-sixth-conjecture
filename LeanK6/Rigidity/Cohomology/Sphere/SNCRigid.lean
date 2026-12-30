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

public import Mathlib.Tactic.LinearCombination
public import LeanK6.Rigidity.Cohomology.Geometry.GeoOrdered
public import LeanK6.Rigidity.Cohomology.Sphere.SNCMoving
public import LeanK6.Rigidity.Cohomology.Sphere.KOWind
public import LeanK6.Rigidity.FramedBraids.Lifts
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Configurations with selected points in a disk and the remaining
points strictly outside it can be joined without changing that split. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Rotate
open Set Metric Topology Filter
open scoped BigOperators
set_option maxHeartbeats 1150000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

theorem disk_away (c : ℂ) {r : ℝ} (hr : 0 < r) (F : Set ℂ) (fin : F.Finite) :
    IsPathConnected (ball c r \ F) := by
  let e : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall c r
  have es : e.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have inj : Function.Injective e := by
    rw [← Set.injOn_univ,←es]
    exact e.injOn
  have ran : range e = ball c r := by
    rw [←image_univ,←es,e.image_source_eq_target]
    exact OpenPartialHomeomorph.univBall_target c hr
  have fc : (e ⁻¹' F).Countable := (fin.preimage inj.injOn).countable
  have hk : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Nat.one_lt_ofNat
  change IsPathConnected (ball c r ∩ Fᶜ)
  rw [←ran,←image_preimage_eq_range_inter,preimage_compl]
  exact (fc.isPathConnected_compl_of_one_lt_rank hk).image
    (OpenPartialHomeomorph.continuous_univBall c r)

def exterior (c : ℂ) (r : ℝ) : Set ℂ := {z | r < ‖z-c‖}

theorem exterior_open (c : ℂ) (r : ℝ) : IsOpen (exterior c r) :=
  isOpen_lt continuous_const ((continuous_id.sub continuous_const).norm)

theorem exterior_away (c : ℂ) {r : ℝ} (hr : 0 < r) (F : Set ℂ) (fin : F.Finite) :
    IsPathConnected (exterior c r \ F) := by
  let f (t : ℂ) := c+t⁻¹
  have inj : Function.Injective f := fun x y h => inv_injective (add_left_cancel h)
  let B := insert 0 (f ⁻¹' F)
  have fB : B.Finite := (fin.preimage inj.injOn).insert 0
  let V := ball (0:ℂ) r⁻¹ \ B
  have hv : IsPathConnected V := disk_away 0 (inv_pos.mpr hr) B fB
  have nz (x : ℂ) (hx : x ∈ V) : x ≠ 0 :=
    fun h => hx.2 (h.symm ▸ mem_insert _ _)
  have cont : ContinuousOn f V := continuousOn_const.add (continuousOn_id.inv₀ nz)
  have image : f '' V = exterior c r \ F := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨?_,fun m => hx.2 (mem_insert_of_mem _ m)⟩
      change r < ‖c+x⁻¹-c‖
      rw [add_sub_cancel_left,norm_inv]
      apply (lt_inv_comm₀ hr (norm_pos_iff.mpr (nz x hx))).mpr
      exact (mem_ball_zero_iff.mp hx.1)
    · intro hy
      have hy' : r < ‖y-c‖ := hy.1
      have t0 : y-c ≠ 0 := norm_pos_iff.mp (hr.trans hy')
      let x := (y-c)⁻¹
      have e : f x = y := by simp [f,x]
      refine ⟨x,⟨?_,?_⟩,e⟩
      · change x ∈ ball (0:ℂ) r⁻¹
        rw [mem_ball_zero_iff,norm_inv]
        exact (inv_lt_inv₀ (hr.trans hy') hr).mpr hy'
      · intro h
        rcases mem_insert_iff.mp h with q|q
        · exact inv_ne_zero t0 q
        · exact hy.2 (e ▸ q)
  rw [←image]
  exact hv.image' cont

end LeanK6.PeriodMaps.Sphere.Geo.Rotate
end

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Rotate
open Set Metric Topology Filter
open scoped unitInterval
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 185000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {m : ℕ} (U : Fin m → Set ℂ)

abbrev Cell := {x : Conf m // ∀ i, x.val i ∈ U i}

abbrev Cell.point {U : Fin m → Set ℂ} (x : Cell U) (i : Fin m) := x.val.val i

def board (x y : Cell U) (dis : ∀ i j, x.point i ≠ y.point j) (s : Finset (Fin m)) :
    Cell U :=
  ⟨⟨fun i => if i ∈ s then y.point i else x.point i,by
    intro i j h
    by_cases hi : i∈s <;> by_cases hj : j∈s
    · exact y.val.property (by simpa only [hi,hj,ite_true] using! h)
    · exact (dis j i (by simpa only [hi,hj,ite_true,ite_false] using! h.symm)).elim
    · exact (dis i j (by simpa only [hi,hj,ite_true,ite_false] using! h)).elim
    · exact x.val.property (by simpa only [hi,hj,ite_false] using! h)⟩,by
      intro i
      change (if i∈s then y.point i else x.point i) ∈ U i
      split_ifs
      · exact y.property i
      · exact x.property i⟩

theorem board_point (x y : Cell U) (dis : ∀ i j, x.point i ≠ y.point j) (s : Finset (Fin m))
    (i : Fin m) : (board U x y dis s).point i = if i∈s then y.point i else x.point i := rfl

theorem board_empty (x y : Cell U) (dis : ∀ i j, x.point i ≠ y.point j) :
    board U x y dis ∅ = x :=
  Subtype.ext (Subtype.ext (funext fun i => by
    change (board U x y dis ∅).point i = x.point i
    rw [board_point,ite_eq_right (Finset.notMem_empty _)]))

theorem board_full (x y : Cell U) (dis : ∀ i j, x.point i ≠ y.point j) :
    board U x y dis Finset.univ = y :=
  Subtype.ext (Subtype.ext (funext fun i => by
    change (board U x y dis Finset.univ).point i = y.point i
    rw [board_point,ite_eq_left (Finset.mem_univ _)]))

variable (reach : ∀ i (F : Set ℂ), F.Finite → IsPathConnected (U i \ F))
include reach

theorem board_step (x y : Cell U) (dis : ∀ i j, x.point i ≠ y.point j)
    (s : Finset (Fin m)) (i : Fin m) (hi : i ∉ s) :
    Joined (board U x y dis s) (board U x y dis (insert i s)) := by
  let b := board U x y dis s
  let F := Set.range (fun j : {j : Fin m // j ≠ i} => b.point j.val)
  have fin : F.Finite := Set.finite_range _
  have xb : b.point i ∈ U i \ F := by
    refine ⟨b.property i,?_⟩
    rintro ⟨j,e⟩
    exact j.property (b.val.property e)
  have yb : y.point i ∈ U i \ F := by
    refine ⟨y.property i,?_⟩
    rintro ⟨j,e⟩
    change (board U x y dis s).point j.val = y.point i at e
    rw [board_point] at e
    split_ifs at e
    · exact j.property (y.val.property e)
    · exact (dis j.val i) e
  let h := (reach i F fin).joinedIn (b.point i) xb (y.point i) yb
  let p := h.somePath
  let u (t : I) (j : Fin m) := if j=i then p t else b.point j
  have nu (t : I) (j : Fin m) (hj : j ≠ i) : p t ≠ b.point j := by
    intro eq
    apply (h.somePath_mem t).2
    exact ⟨⟨j,hj⟩,eq.symm⟩
  have inj (t : I) : Function.Injective (u t) := by
    intro j k e
    by_cases hj : j=i
    · by_cases hk : k=i
      · exact hj.trans hk.symm
      · exact (nu t k hk (by simpa only [u,hj,hk,ite_true,ite_false] using! e)).elim
    · by_cases hk : k=i
      · exact (nu t j hj (by simpa only [u,hj,hk,ite_true,ite_false] using! e.symm)).elim
      · exact b.val.property (by simpa only [u,hj,hk,ite_false] using! e)
  have live (t : I) (j : Fin m) : u t j ∈ U j := by
    by_cases hj : j=i
    · subst j
      simpa only [u,ite_eq_left rfl] using! (h.somePath_mem t).1
    · simpa only [u,ite_eq_right hj] using! b.property j
  let lift (t : I) : Cell U := ⟨⟨u t,inj t⟩,live t⟩
  have cu : Continuous (fun t => u t) := by
    apply continuous_pi
    intro j
    by_cases hj : j=i
    · simpa only [u,ite_eq_left hj] using! p.continuous
    · simpa only [u,ite_eq_right hj] using! (continuous_const (y:=b.point j))
  refine ⟨⟨⟨lift,(cu.subtype_mk (fun t => inj t)).subtype_mk (fun t => live t)⟩,?_,?_⟩⟩
  · apply Subtype.ext
    apply Subtype.ext
    funext j
    change u 0 j = b.point j
    by_cases hj : j=i
    · subst j
      simp only [u,ite_eq_left rfl]
      exact p.source
    · simp only [u,ite_eq_right hj]
  · apply Subtype.ext
    apply Subtype.ext
    funext j
    change u 1 j = (board U x y dis (insert i s)).point j
    rw [board_point]
    by_cases hj : j=i
    · subst j
      simp only [u,ite_eq_left rfl,Finset.mem_insert_self]
      exact p.target
    · change (if j=i then p 1 else (board U x y dis s).point j) = _
      rw [ite_eq_right hj,board_point]
      simp only [Finset.mem_insert,hj,false_or]

theorem cell_joined_disjoint (x y : Cell U) (dis : ∀ i j, x.point i ≠ y.point j) : Joined x y := by
  have h (s : Finset (Fin m)) : Joined x (board U x y dis s) := by
    induction s using Finset.induction_on with
    | empty => rw [board_empty]
    | insert i s hi ih => exact ih.trans (board_step U reach x y dis s i hi)
  exact board_full U x y dis ▸ h Finset.univ

theorem cell_joined (op : ∀ i, IsOpen (U i)) (x y : Cell U) : Joined x y := by
  let A := Set.range (fun p : Fin m × Fin m => x.point p.1 - x.point p.2)
  let B := Set.range (fun p : Fin m × Fin m => y.point p.1 - x.point p.2)
  have fin : (A ∪ B).Finite := (Set.finite_range _).union (Set.finite_range _)
  have good : ∀ᶠ t in 𝓝 (0:ℂ), ∀ i, x.point i+t ∈ U i := by
    apply Filter.eventually_all.mpr
    intro i
    have h : ContinuousAt (fun t : ℂ => x.point i+t) 0 :=
      (continuous_const.add continuous_id).continuousAt
    apply h.eventually
    exact (op i).mem_nhds (by change x.point i + 0 ∈ U i; simpa using! x.property i)
  obtain ⟨t,ht,new⟩ := (infinite_of_mem_nhds (0:ℂ) good).exists_notMem_finite fin
  let z : Cell U :=
    ⟨⟨fun i => x.point i+t,fun _ _ h => x.val.property (add_right_cancel h)⟩,ht⟩
  have xz : ∀ i j, x.point i ≠ z.point j := by
    intro i j e
    apply new
    apply Or.inl
    refine ⟨(i,j),?_⟩
    change x.point i - x.point j = t
    change x.point i = x.point j + t at e
    linear_combination e
  have zy : ∀ i j, z.point i ≠ y.point j := by
    intro i j e
    apply new
    apply Or.inr
    refine ⟨(j,i),?_⟩
    change y.point j - x.point i = t
    change x.point i + t = y.point j at e
    linear_combination -e
  exact (cell_joined_disjoint U reach x z xz).trans (cell_joined_disjoint U reach z y zy)

omit reach

def regions (S : Finset (Fin m)) (c : ℂ) (r : ℝ) (i : Fin m) : Set ℂ :=
  if i ∈ S then ball c r else exterior c r

theorem regions_open (S : Finset (Fin m)) (c : ℂ) (r : ℝ) (i : Fin m) :
    IsOpen (regions S c r i) := by
  unfold regions
  split_ifs
  · exact isOpen_ball
  · exact exterior_open _ _

theorem regions_joined (S : Finset (Fin m)) (c : ℂ) {r : ℝ} (hr : 0 < r)
    (x y : Cell (regions S c r)) : Joined x y :=
  cell_joined (regions S c r)
    (fun i F h => by unfold regions; split_ifs; exact disk_away c hr F h; exact exterior_away c hr F h)
    (regions_open S c r) x y

end LeanK6.PeriodMaps.Sphere.Geo.Rotate
end


/-! Positive rigid rotations of a separated subset with fixed frame coordinates. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Rotate
open LeanK6.PeriodMaps.Atlas LeanK6.PeriodMaps.Atlas.PathClasses
open LeanK6.ColoredSpheres.Braid DiskBraids
open Set Metric Topology Filter
open scoped unitInterval
set_option maxHeartbeats 1450000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 175000
set_option linter.unusedSectionVars false

def positiveCircle : Path (1:Circle) 1 where
  toFun t := Circle.exp (2*Real.pi*t.val)
  continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul continuous_subtypeVal)
  source' := by simp
  target' := by simp [Circle.exp_two_pi]

theorem positiveCircle_val (t : I) :
    (positiveCircle t : ℂ) = Complex.exp ((t.val:ℂ)*(2*Real.pi*Complex.I)) := by
  change (Circle.exp (2*Real.pi*t.val) : ℂ) = _
  rw [Circle.coe_exp]
  congr 1
  push_cast
  ring

variable {m : ℕ} (S : Finset (Fin m)) (c : ℂ) {r : ℝ}

def coordinate (u : Circle) (x : Conf m) (i : Fin m) : ℂ :=
  if i∈S then c+(u:ℂ)*(x.val i-c) else x.val i

theorem coordinate_radius (u : Circle) (x : Conf m) (i : Fin m) :
    ‖coordinate S c u x i-c‖ = ‖x.val i-c‖ := by
  unfold coordinate
  split_ifs
  · rw [add_sub_cancel_left,norm_mul,Circle.norm_coe,one_mul]
  · rfl

theorem coordinate_injective (u : Circle) (x : Cell (regions S c r)) :
    Function.Injective (coordinate S c u x.val) := by
  intro i j e
  by_cases hi : i∈S <;> by_cases hj : j∈S
  · have h : c+(u:ℂ)*(x.point i-c) = c+(u:ℂ)*(x.point j-c) := by
      simpa only [coordinate,ite_eq_left hi,ite_eq_left hj] using! e
    exact x.val.property (sub_left_inj.mp (mul_left_cancel₀ u.coe_ne_zero (add_left_cancel h)))
  · have h₁ := x.property i
    have h₂ := x.property j
    rw [regions,ite_eq_left hi,mem_ball,dist_eq_norm] at h₁
    rw [regions,ite_eq_right hj] at h₂
    change r < ‖x.point j-c‖ at h₂
    rw [←coordinate_radius S c u x.val i,e,coordinate_radius] at h₁
    exact (not_lt_of_ge h₁.le h₂).elim
  · have h₁ := x.property i
    have h₂ := x.property j
    rw [regions,ite_eq_right hi] at h₁
    change r < ‖x.point i-c‖ at h₁
    rw [regions,ite_eq_left hj,mem_ball,dist_eq_norm] at h₂
    rw [←coordinate_radius S c u x.val j,←e,coordinate_radius] at h₂
    exact (not_lt_of_ge h₂.le h₁).elim
  · exact x.val.property (by simpa only [coordinate,ite_eq_right hi,ite_eq_right hj] using! e)

def rotated (u : Circle) (x : Cell (regions S c r)) : Conf m :=
  ⟨coordinate S c u x.val,coordinate_injective S c u x⟩

theorem rotated_one (x : Cell (regions S c r)) : rotated S c 1 x = x.val := by
  apply Subtype.ext
  funext i
  change coordinate S c 1 x.val i = x.point i
  unfold coordinate
  split_ifs
  · change c+(1:ℂ)*(x.point i-c)=x.point i
    ring
  · rfl

def rotationMap : C(Circle × Cell (regions S c r),Conf m) :=
  ⟨fun w => rotated S c w.1 w.2,by
    have q (i : Fin m) : Continuous (fun w : Circle × Cell (regions S c r) => w.2.point i) :=
      (continuous_apply i).comp (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd))
    have d (i : Fin m) : Continuous (fun w : Circle × Cell (regions S c r) =>
        coordinate S c w.1 w.2.val i) := by
      by_cases hi : i∈S
      · simpa only [coordinate,ite_eq_left hi] using! continuous_const.add
          ((continuous_subtypeVal.comp continuous_fst).mul ((q i).sub continuous_const))
      · simpa only [coordinate,ite_eq_right hi] using! q i
    exact (continuous_pi d).subtype_mk
      (fun w => coordinate_injective S c w.1 w.2)⟩

def atConfig (x : Cell (regions S c r)) : C(Circle,Conf m) :=
  (rotationMap S c).comp ⟨fun u => (u,x),continuous_id.prodMk continuous_const⟩

def rigid (x : Cell (regions S c r)) : Path x.val x.val :=
  (positiveCircle.map (atConfig S c x).continuous).cast
    (rotated_one S c x).symm (rotated_one S c x).symm

theorem rigid_position (x : Cell (regions S c r)) (t : I) (i : Fin m) :
    (rigid S c x t).val i = coordinate S c (positiveCircle t) x.val i := rfl

def toPoints (x : Cell (regions S c r)) : C(Circle,Points m) :=
  (⟨q,(full m).cont⟩ : C(Conf m,Points m)).comp (atConfig S c x)

def moveConfig {x y : Cell (regions S c r)} (p : Path x y) :
    ContinuousMap.Homotopy (toPoints S c x) (toPoints S c y) where
  toFun w := q (rotated S c w.2 (p w.1))
  continuous_toFun := (full m).cont.comp ((rotationMap S c).continuous.comp
    (continuous_snd.prodMk (p.continuous.comp continuous_fst)))
  map_zero_left u := by change q (rotated S c u (p 0)) = q (rotated S c u x); rw [p.source]
  map_one_left u := by change q (rotated S c u (p 1)) = q (rotated S c u y); rw [p.target]

theorem rigid_relocate {x y : Cell (regions S c r)} (p : Path x y) :
    ∃ g : Disk m, (Sheet.atlas m).T ((rigid S c x).map (full m).cont) =
        g * (Sheet.atlas m).T ((rigid S c y).map (full m).cont) * g⁻¹ := by
  let H := moveConfig S c p
  let A := Sheet.atlas m
  let g := A.T (Geo.movingStem H 1)
  refine ⟨g,?_⟩
  have h := Geo.moving_holonomy H A 1 (PathClasses.loop positiveCircle)
  change (A.T (positiveCircle.map (toPoints S c x).continuous))⁻¹ =
    g * (A.T (positiveCircle.map (toPoints S c y).continuous))⁻¹ * g⁻¹ at h
  have t_x : A.T (positiveCircle.map (toPoints S c x).continuous) =
      A.T ((rigid S c x).map (full m).cont) :=
    PointCollisions.same_transport _ _ (fun t => rfl)
  have t_y : A.T (positiveCircle.map (toPoints S c y).continuous) =
      A.T ((rigid S c y).map (full m).cont) :=
    PointCollisions.same_transport _ _ (fun t => rfl)
  rw [t_x,t_y] at h
  simpa only [mul_inv_rev,inv_inv,mul_assoc] using! congrArg Inv.inv h

def rigidFramed (x : Cell (regions S c r))
    (f : LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts.Frames m) :
    Path ((x.val,f) : LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts.Ordered m) (x.val,f) :=
  (rigid S c x).prod (Path.refl f)

theorem rigidFramed_points (x : Cell (regions S c r))
    (f : LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts.Frames m) :
    (rigidFramed S c x f).map continuous_fst = rigid S c x := rfl

theorem rigidFramed_frames (x : Cell (regions S c r))
    (f : LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts.Frames m) :
    (rigidFramed S c x f).map continuous_snd = Path.refl f := rfl

end LeanK6.PeriodMaps.Sphere.Geo.Rotate
end

/-!
The canonical positive circle agrees with the slit-chart full turn. Any chosen set of
labels can be placed in a prefix.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Rotate
open LeanK6.PeriodMaps.Atlas LeanK6.PeriodMaps.Atlas.PathClasses
open LeanK6.ColoredSpheres.Braid DiskBraids
open LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.Optic
open Set Metric Topology Filter
open scoped unitInterval
set_option maxHeartbeats 1350000
set_option maxRecDepth 4900
set_option synthInstance.maxHeartbeats 170000
set_option linter.unusedSectionVars false

def blockSet (m l k : ℕ) : Finset (Fin m) := Finset.univ.filter (PointCollisions.inside l k)
def blockRadius (m : ℕ) : ℝ := (m:ℝ)+1/2

theorem blockRadius_pos (m : ℕ) : 0 < blockRadius m := by
  unfold blockRadius
  positivity

theorem contact_val : Meridian.contact.val = 1 := by
  have e := congrArg Subtype.val Meridian.rim.source
  rw [Meridian.rim_val] at e
  simpa using! e.symm

theorem blockCell_mem {m l k : ℕ} (i : Fin m) :
    (PointCollisions.entry m l k Meridian.contact).val i ∈ regions (blockSet m l k) 0 (blockRadius m) i := by
  have hi : i ∈ blockSet m l k ↔ PointCollisions.inside l k i := by simp [blockSet]
  have im : (i.val:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  have mn : (1:ℝ) ≤ m := by
    have := (Nat.zero_le i.val)
    exact_mod_cast Nat.succ_le_of_lt (this.trans_lt i.isLt)
  by_cases hs : i ∈ blockSet m l k
  · rw [regions,ite_eq_left hs,mem_ball_zero_iff]
    change ‖PointCollisions.arc m l k Meridian.contact.val i‖ < blockRadius m
    rw [PointCollisions.arc_inner (hi.mp hs),contact_val,mul_one]
    rw [←Complex.ofReal_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    unfold blockRadius
    linarith
  · rw [regions,ite_eq_right hs]
    change blockRadius m < ‖PointCollisions.arc m l k Meridian.contact.val i - 0‖
    rw [sub_zero]
    unfold blockRadius
    by_cases h : i.val < l
    · rw [PointCollisions.arc_left h]
      have e : (i.val:ℂ)-2*(m:ℂ) = Complex.ofReal ((i.val:ℝ)-2*(m:ℝ)) := by push_cast; rfl
      rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith : (i.val:ℝ)-2*m ≤ 0)]
      linarith
    · have hk : l+k ≤ i.val := by
        by_contra! a
        exact hs (hi.mpr ⟨Nat.le_of_not_gt h,a⟩)
      rw [PointCollisions.arc_right hk]
      have e : (i.val:ℂ)+2*(m:ℂ) = Complex.ofReal ((i.val:ℝ)+2*(m:ℝ)) := by push_cast; rfl
      rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      have nz : 0 ≤ (i.val:ℝ) := Nat.cast_nonneg _
      linarith

def blockCell (m l k : ℕ) : Cell (regions (blockSet m l k) 0 (blockRadius m)) :=
  ⟨PointCollisions.entry m l k Meridian.contact,blockCell_mem⟩

theorem block_rotation {m l k : ℕ} (h : l+k ≤ m) :
    (Sheet.atlas m).T ((rigid (blockSet m l k) 0 (blockCell m l k)).map (full m).cont) =
      twist m l k := by
  refine (PointCollisions.same_transport _ (Meridian.rim.map (PointCollisions.image_cont m l k)) ?_).trans
    (Meridian.winding h)
  intro t
  apply congrArg q
  apply Subtype.ext
  funext i
  change coordinate (blockSet m l k) 0 (positiveCircle t) (PointCollisions.entry m l k Meridian.contact) i =
    PointCollisions.arc m l k (Meridian.rim t).val i
  have e : (positiveCircle t : ℂ) = (Meridian.rim t).val :=
    (positiveCircle_val t).trans (Meridian.rim_val t).symm
  have hi : i ∈ blockSet m l k ↔ PointCollisions.inside l k i := by simp [blockSet]
  by_cases hs : i ∈ blockSet m l k
  · unfold coordinate
    rw [ite_eq_left hs]
    change 0+(positiveCircle t : ℂ)*(PointCollisions.arc m l k Meridian.contact.val i-0) = _
    rw [PointCollisions.arc_inner (hi.mp hs),PointCollisions.arc_inner (hi.mp hs),contact_val,mul_one,
      sub_zero,zero_add,e,mul_comm]
  · unfold coordinate
    rw [ite_eq_right hs]
    change PointCollisions.arc m l k Meridian.contact.val i = _
    by_cases hh : i.val < l
    · rw [PointCollisions.arc_left hh,PointCollisions.arc_left hh]
    · have ht : l+k ≤ i.val := by
        by_contra! a
        exact hs (hi.mpr ⟨Nat.le_of_not_gt hh,a⟩)
      rw [PointCollisions.arc_right ht,PointCollisions.arc_right ht]

theorem prefix_permutation {m : ℕ} (S : Finset (Fin m)) :
    ∃ perm : Equiv.Perm (Fin m), ∀ i, i ∈ S ↔ perm i ∈ blockSet m 0 S.card := by
  classical
  let k := S.card
  have km : k ≤ m := by simpa only [Fintype.card_fin] using! S.card_le_univ
  let P := blockSet m 0 k
  have mem (i : Fin m) : i ∈ P ↔ i.val < k := by simp [P,blockSet,PointCollisions.inside]
  let E : ↥P ≃ Fin k :=
    ⟨fun z => ⟨z.val.val,(mem z.val).mp z.property⟩,
      fun i => ⟨i.castLE km,(mem (i.castLE km)).mpr i.isLt⟩,
      fun z => Subtype.ext (Fin.ext rfl),fun j => Fin.ext rfl⟩
  have h : P.card = k := by rw [←Fintype.card_coe,Fintype.card_congr E,Fintype.card_fin]
  let e : ↥S ≃ ↥P := Finset.equivOfCardEq h.symm
  refine ⟨e.extendSubtype,fun i => ?_⟩
  exact ⟨e.extendSubtype_mem i,fun p => by_contra fun n => (e.extendSubtype_not_mem i n) p⟩

end LeanK6.PeriodMaps.Sphere.Geo.Rotate
end

/-!
Positive affine scalings and translations give a homotopy of the uncolored
configuration map.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Rotate
open LeanK6.PeriodMaps.Atlas LeanK6.PeriodMaps.Atlas.PathClasses
open LeanK6.ColoredSpheres.Braid DiskBraids
open Set Metric Topology Filter
open scoped unitInterval
set_option maxHeartbeats 1450000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {m : ℕ}

def affineConfig (a b : ℂ) (ha : a ≠ 0) (x : Conf m) : Conf m :=
  ⟨fun i => b+a*x.val i,fun i j h => x.property (mul_left_cancel₀ ha (add_left_cancel h))⟩

def affineMap (a b : ℂ) (ha : a ≠ 0) : C(Conf m,Conf m) := by
  have h (i : Fin m) : Continuous (fun x : Conf m => b+a*x.val i) :=
    continuous_const.add (continuous_const.mul ((continuous_apply i).comp continuous_subtypeVal))
  exact ⟨affineConfig a b ha,(continuous_pi h).subtype_mk
    (fun x => (affineConfig a b ha x).property)⟩

def affineFactor (a : ℝ) (t : I) := 1-t.val+a*t.val

theorem affineFactor_pos {a : ℝ} (ha : 0 < a) (t : I) : 0 < affineFactor a t := by
  by_cases h : t.val = 0
  · simp [affineFactor,h]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2)
      (mul_pos ha (lt_of_le_of_ne t.property.1 (Ne.symm h)))

def pointsMap (m : ℕ) : C(Conf m,Points m) := ⟨q,(full m).cont⟩

def affineHom {a : ℝ} (ha : 0 < a) (b : ℂ) :
    ContinuousMap.Homotopy (pointsMap m)
      ((pointsMap m).comp (affineMap (a:ℂ) b (Complex.ofReal_ne_zero.mpr ha.ne'))) := by
  let h (w : I × Conf m) := affineConfig (affineFactor a w.1 : ℂ) ((w.1.val:ℂ)*b)
    (Complex.ofReal_ne_zero.mpr (affineFactor_pos ha w.1).ne') w.2
  have c (i : Fin m) : Continuous (fun w : I × Conf m => (h w).val i) := by
    change Continuous (fun w : I × Conf m => (w.1.val:ℂ)*b +
      (affineFactor a w.1:ℂ)*w.2.val i)
    have h₁ : Continuous (fun w : I × Conf m => w.1.val) := continuous_subtypeVal.comp continuous_fst
    have h₂ : Continuous (fun w : I × Conf m => affineFactor a w.1) :=
      (continuous_const.sub h₁).add (continuous_const.mul h₁)
    have h₃ : Continuous (fun w : I × Conf m => w.2.val i) :=
      (continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd)
    exact ((Complex.continuous_ofReal.comp h₁).mul continuous_const).add
      ((Complex.continuous_ofReal.comp h₂).mul h₃)
  refine ⟨⟨fun w => q (h w),(full m).cont.comp ((continuous_pi c).subtype_mk
    (fun w => (h w).property))⟩,?_,?_⟩
  · intro x
    apply congrArg q
    apply Subtype.ext
    funext i
    change (Complex.ofReal ((0:I):ℝ))*b+(affineFactor a 0:ℂ)*x.val i = x.val i
    simp [affineFactor]
  · intro x
    apply congrArg q
    apply Subtype.ext
    funext i
    change (Complex.ofReal ((1:I):ℝ))*b+(affineFactor a 1:ℂ)*x.val i = b + (a:ℂ)*x.val i
    simp [affineFactor]

theorem affine_relocate {a : ℝ} (ha : 0 < a) (b : ℂ) {x : Conf m} (p : Path x x) :
    ∃ g : Disk m, (Sheet.atlas m).T
      ((p.map (affineMap (a:ℂ) b (Complex.ofReal_ne_zero.mpr ha.ne')).continuous).map (full m).cont) =
        g * (Sheet.atlas m).T (p.map (full m).cont) * g⁻¹ := by
  let H := affineHom (m:=m) ha b
  let D := Sheet.atlas m
  let g := D.T (Geo.movingStem H x)
  let p' := (p.map (affineMap (a:ℂ) b (Complex.ofReal_ne_zero.mpr ha.ne')).continuous).map (full m).cont
  have h := Geo.moving_holonomy H D x (PathClasses.loop p)
  change (D.T (p.map (full m).cont))⁻¹ = g * (D.T p')⁻¹ * g⁻¹ at h
  have e : D.T (p.map (full m).cont) = g * D.T p' * g⁻¹ := by
    simpa only [mul_inv_rev,inv_inv,mul_assoc] using! congrArg Inv.inv h
  refine ⟨g⁻¹,?_⟩
  change D.T p' = g⁻¹ * D.T (p.map (full m).cont) * (g⁻¹)⁻¹
  rw [e]
  group

variable {S S' : Finset (Fin m)} (perm : Equiv.Perm (Fin m))
  (agree : ∀ i, i∈S ↔ perm i∈S') {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (c : ℂ)

def affineCell (x : Cell (regions S' 0 R)) : Cell (regions S c r) := by
  let a := r/R
  have ha : 0 < a := div_pos hr hR
  let y := affineConfig (a:ℂ) c (Complex.ofReal_ne_zero.mpr ha.ne') (permute perm x.val)
  refine ⟨y,?_⟩
  have ae : a*R=r := div_mul_cancel₀ _ hR.ne'
  have e (i : Fin m) : ‖y.val i-c‖=a*‖x.point (perm i)‖ := by
    change ‖c+(a:ℂ)*x.point (perm i)-c‖=_
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  intro i
  have hu := x.property (perm i)
  by_cases hi : i∈S
  · rw [regions,ite_eq_left hi,mem_ball,dist_eq_norm,e,←ae]
    rw [regions,ite_eq_left ((agree i).mp hi),mem_ball_zero_iff] at hu
    exact mul_lt_mul_of_pos_left hu ha
  · rw [regions,ite_eq_right hi]
    rw [regions,ite_eq_right (fun h => hi ((agree i).mpr h))] at hu
    change r < ‖y.val i-c‖
    change R < ‖x.point (perm i)-0‖ at hu
    rw [sub_zero] at hu
    rw [e,←ae]
    exact mul_lt_mul_of_pos_left hu ha

theorem affineCell_point (x : Cell (regions S' 0 R)) (i : Fin m) :
    (affineCell perm agree hr hR c x).point i = c+ (Complex.ofReal (r/R))*x.point (perm i) := rfl

theorem affine_rigid_position (x : Cell (regions S' 0 R)) (t : I) (i : Fin m) :
    (rigid S c (affineCell perm agree hr hR c x) t).val i =
      c+(Complex.ofReal (r/R))*((rigid S' 0 x t).val (perm i)) := by
  simp only [rigid_position,coordinate]
  by_cases hi : i∈S
  · rw [ite_eq_left hi,ite_eq_left ((agree i).mp hi)]
    change c+(positiveCircle t:ℂ)*((affineCell perm agree hr hR c x).point i-c) =
      c+(Complex.ofReal (r/R))*(0+(positiveCircle t:ℂ)*(x.point (perm i)-0))
    rw [affineCell_point]
    ring
  · rw [ite_eq_right hi,ite_eq_right (fun h => hi ((agree i).mpr h))]
    exact affineCell_point perm agree hr hR c x i

end LeanK6.PeriodMaps.Sphere.Geo.Rotate
end

/-!
Artin class of a positive rigid disk rotation for arbitrary centers, affine frames and
access paths.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Rotate
open LeanK6.PeriodMaps.Atlas LeanK6.PeriodMaps.Atlas.PathClasses
open LeanK6.ColoredSpheres.Braid DiskBraids
open Set Metric Topology Filter
open scoped unitInterval
set_option maxHeartbeats 1600000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 190000
set_option linter.unusedSectionVars false

variable {m : ℕ} (S : Finset (Fin m)) (c : ℂ) {r : ℝ} (hr : 0 < r)
  (x : Cell (regions S c r))
include hr

/-- Transport for a positive rigid rotation is a conjugate of the
canonical positive full turn. No relative order is imposed on the
points or on labels in the chosen subset. -/
theorem rigid_transport :
    ∃ g : Disk m, (Sheet.atlas m).T ((rigid S c x).map (full m).cont) =
        g * twist m 0 S.card * g⁻¹ := by
  obtain ⟨perm,hperm⟩ := prefix_permutation S
  let B := blockSet m 0 S.card
  let R := blockRadius m
  have hR : 0 < R := blockRadius_pos m
  let y : Cell (regions B 0 R) := blockCell m 0 S.card
  let x' : Cell (regions S c r) := affineCell perm hperm hr hR c y
  obtain ⟨stem⟩ := regions_joined S c hr x x'
  obtain ⟨g,hg⟩ := rigid_relocate S c stem
  let p := (rigid B 0 y).map (permute perm).continuous
  let a := r/R
  have ha : 0 < a := div_pos hr hR
  let e := affineMap (m:=m) (a:ℂ) c (Complex.ofReal_ne_zero.mpr ha.ne')
  obtain ⟨h,hh⟩ := affine_relocate ha c p
  have h_scale : (Sheet.atlas m).T ((rigid S c x').map (full m).cont) =
      (Sheet.atlas m).T ((p.map e.continuous).map (full m).cont) := by
    apply PointCollisions.same_transport
    intro t
    apply congrArg q
    apply Subtype.ext
    funext i
    exact affine_rigid_position perm hperm hr hR c y t i
  have h_perm : (Sheet.atlas m).T (p.map (full m).cont) =
      (Sheet.atlas m).T ((rigid B 0 y).map (full m).cont) :=
    PointCollisions.same_transport _ _ (fun t => q_permute perm (rigid B 0 y t))
  have hf : 0+S.card ≤ m := by simpa only [zero_add,Fintype.card_fin] using! S.card_le_univ
  have std : (Sheet.atlas m).T ((rigid B 0 y).map (full m).cont) = twist m 0 S.card :=
    block_rotation hf
  refine ⟨g*h,?_⟩
  rw [hg,h_scale,hh,h_perm,std]
  group

/-- The Artin representation reads inverse transport. In these
conventions a positively rotating disk gives the inverse full twist. -/
theorem rigid_artin_read (stem : Path (q (origin m)) (q x.val)) :
    ∃ g : Disk m, (identification m).e
      (loop ((stem.trans ((rigid S c x).map (full m).cont)).trans stem.symm)) =
        g * (twist m 0 S.card)⁻¹ * g⁻¹ := by
  let D := Sheet.atlas m
  obtain ⟨g,h⟩ := rigid_transport S c hr x
  refine ⟨D.T stem * g,?_⟩
  change D.holonomy (q (origin m))
    (loop ((stem.trans ((rigid S c x).map (full m).cont)).trans stem.symm)) = _
  rw [D.stem_holonomy,D.holonomy_loop,h]
  group

theorem rigid_artin_negative (stem : Path (q (origin m)) (q x.val)) :
    ∃ g : Disk m, (identification m).e
      (loop ((stem.trans ((rigid S c x).symm.map (full m).cont)).trans stem.symm)) =
        g * twist m 0 S.card * g⁻¹ := by
  let D := Sheet.atlas m
  obtain ⟨g,h⟩ := rigid_transport S c hr x
  refine ⟨D.T stem * g,?_⟩
  change D.holonomy (q (origin m))
    (loop ((stem.trans ((rigid S c x).symm.map (full m).cont)).trans stem.symm)) = _
  rw [D.stem_holonomy,D.holonomy_loop,←Path.map_symm,D.read_symm,inv_inv,h]
  group

omit hr

variable {α : Type*} (w : List α) (S' : Finset (Fin w.length)) (c' : ℂ)
  {r' : ℝ} (hr' : 0 < r') (y : Cell (regions S' c' r'))
include hr'

theorem rigid_colored_artin (stem : Path (base w) (PointCollisions.cproj w y.val)) :
    ∃ g : Disk w.length, (artin w
      (PointCollisions.around stem ((rigid S' c' y).map (PointCollisions.ccont w)))).val =
        g * (twist w.length 0 S'.card)⁻¹ * g⁻¹ := by
  let D := Sheet.atlas w.length
  let a := stem.map (forget_cont (young w.get))
  obtain ⟨g,h⟩ := rigid_transport S' c' hr' y
  refine ⟨D.T a*g,?_⟩
  rw [PointCollisions.around_read]
  change D.T a * (D.T (((rigid S' c' y).map (PointCollisions.ccont w)).map
    (forget_cont (young w.get))))⁻¹ * (D.T a)⁻¹ = _
  have e : D.T (((rigid S' c' y).map (PointCollisions.ccont w)).map (forget_cont (young w.get))) =
      D.T ((rigid S' c' y).map (full w.length).cont) :=
    PointCollisions.same_transport _ _ (fun t => rfl)
  rw [e,h]
  group

end LeanK6.PeriodMaps.Sphere.Geo.Rotate
end

/-! Direct construction of the separated disk condition, including
a disk containing all marks for whole-plane rigid rotations. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Rotate
open Set Metric
open scoped BigOperators
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false

variable {m : ℕ} (S : Finset (Fin m)) (c : ℂ) (r : ℝ) (x : Conf m)

def cellOfBounds
    (hi : ∀ i∈S, ‖x.val i-c‖ < r) (ho : ∀ i∉S, r < ‖x.val i-c‖) :
    Cell (regions S c r) := by
  refine ⟨x,?_⟩
  intro i
  by_cases h : i∈S
  · rw [regions,ite_eq_left h,mem_ball,dist_eq_norm]
    exact hi i h
  · rw [regions,ite_eq_right h]
    exact ho i h

theorem wholePlane_cell :
    ∃ R : ℝ, 0 < R ∧ ∃ y : Cell (regions (Finset.univ : Finset (Fin m)) c R), y.val = x := by
  let R := 1 + ∑ i : Fin m, ‖x.val i-c‖
  have pos : 0 < R := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => norm_nonneg _)
  refine ⟨R,pos,cellOfBounds Finset.univ c R x ?_ ?_,rfl⟩
  · intro i _
    have hl : ‖x.val i-c‖ ≤ ∑ i : Fin m, ‖x.val i-c‖ :=
      Finset.single_le_sum (f:=fun j : Fin m => ‖x.val j-c‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    exact hl.trans_lt (by unfold R; linarith)
  · intro i h
    exact (h (Finset.mem_univ _)).elim

end LeanK6.PeriodMaps.Sphere.Geo.Rotate
end
