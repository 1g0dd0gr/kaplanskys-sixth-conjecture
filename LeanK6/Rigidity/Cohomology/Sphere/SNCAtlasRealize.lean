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

public import LeanK6.Rigidity.Cohomology.Geometry.SNCMeridians
public import Mathlib.Topology.Homotopy.Product

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Realizing a prescribed representation of the fundamental group
as concrete atlas transport. First extend it to the path groupoid
by choosing one access path to each point. -/
noncomputable section
namespace LeanK6.PeriodMaps.Atlas.Realize
open CategoryTheory
open LeanK6.PeriodMaps.Atlas.PathClasses
open Set Filter Topology
open scoped unitInterval
set_option maxHeartbeats 1200000
set_option maxRecDepth 4900
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

variable {X G : Type*} [TopologicalSpace X] [Group G]
  {o x y z : X}
attribute [local instance] Path.Homotopic.setoid

abbrev point (x : X) : FundamentalGroupoid (TopCat.of X) := ⟨x⟩

def arrow (p : Path x y) : point x ⟶ point y :=
  FundamentalGroupoid.fromPath (Quotient.mk _ p)

theorem arrow_refl (x : X) : arrow (Path.refl x) = 𝟙 (point x) := rfl

theorem arrow_trans (p : Path x y) (q : Path y z) :
    arrow (p.trans q) = arrow p ≫ arrow q := rfl

theorem arrow_hom {p q : Path x y} (h : Path.Homotopic p q) : arrow p = arrow q :=
  Quotient.sound h

def access [PathConnectedSpace X] (o x : X) : Path o x := by
  classical
  exact if h : x=o then (Path.refl o).cast rfl h else PathConnectedSpace.somePath o x

@[simp] theorem access_base [PathConnectedSpace X] (o : X) : access o o = Path.refl o := by
  classical
  simp [access]

variable (a : ∀ x : X, Path o x)

def based (p : Path x y) : FundamentalGroup X o :=
  FundamentalGroup.fromArrow (X:=TopCat.of X) (x:=o) (arrow (a x) ≫ arrow p ≫ inv (arrow (a y)))

theorem based_refl (x : X) : based a (Path.refl x) = 1 := by
  apply CategoryTheory.End.ext
  change arrow (a x) ≫ arrow (Path.refl x) ≫ inv (arrow (a x)) = 𝟙 (point o)
  rw [arrow_refl]
  simp

theorem based_trans (p : Path x y) (q : Path y z) :
    based a (p.trans q) = based a q * based a p := by
  apply CategoryTheory.End.ext
  change arrow (a x) ≫ arrow (p.trans q) ≫ inv (arrow (a z)) =
    (arrow (a x) ≫ arrow p ≫ inv (arrow (a y))) ≫
      (arrow (a y) ≫ arrow q ≫ inv (arrow (a z)))
  rw [arrow_trans]
  simp [Category.assoc]

theorem based_hom {p q : Path x y} (h : Path.Homotopic p q) :
    based a p = based a q := by unfold based; rw [arrow_hom h]

theorem based_base (ha : a o = Path.refl o) (p : Path o o) :
    based a p = loop p := by
  apply CategoryTheory.End.ext
  change arrow (a o) ≫ arrow p ≫ inv (arrow (a o)) = arrow p
  simp [ha,arrow_refl]

variable (ρ : FundamentalGroup X o →* G)

def read (p : Path x y) : G := (ρ (based a p))⁻¹

theorem read_refl (x : X) : read a ρ (Path.refl x) = 1 := by
  simp only [read,based_refl,map_one,inv_one]

theorem read_trans (p : Path x y) (q : Path y z) :
    read a ρ (p.trans q) = read a ρ p * read a ρ q := by
  simp only [read,based_trans,map_mul,mul_inv_rev]

theorem read_hom {p q : Path x y} (h : Path.Homotopic p q) :
    read a ρ p = read a ρ q := by rw [read,read,based_hom a h]

theorem read_cast {x' y' : X} (p : Path x y) (hx : x' = x) (hy : y' = y) :
    read a ρ (p.cast hx hy) = read a ρ p := by
  subst x' y'
  rfl

theorem read_base (ha : a o = Path.refl o) (p : Path o o) :
    (read a ρ p)⁻¹ = ρ (loop p) := by
  rw [read,inv_inv,based_base a ha]

end LeanK6.PeriodMaps.Atlas.Realize
end

/-! Trivializations over simply connected open subsets. Their gauges
have locally constant transition functions because short paths
can be chosen in overlaps. -/
noncomputable section
namespace LeanK6.PeriodMaps.Atlas.Realize
open LeanK6.PeriodMaps.Atlas
open Set Filter Topology
open scoped unitInterval
set_option maxHeartbeats 1250000
set_option maxRecDepth 4900
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

structure Neighborhoods (X : Type*) [TopologicalSpace X] where
  Index : Type*
  U : Index → Set X
  op i : IsOpen (U i)
  covers (x : X) : ∃ i, x ∈ U i
  pathConnected i : PathConnectedSpace (U i)
  ambientHom i {x y : U i} (p q : Path x y) :
    Path.Homotopic (p.map continuous_subtypeVal) (q.map continuous_subtypeVal)

def Neighborhoods.fromSimplyConnected {X ι : Type*} [TopologicalSpace X]
    (U : ι → Set X) (op : ∀ i, IsOpen (U i)) (covers : ∀ x, ∃ i, x ∈ U i)
    (simple : ∀ i, SimplyConnectedSpace (U i)) : Neighborhoods X where
  Index := ι
  U := U
  op := op
  covers := covers
  pathConnected i := letI := simple i; inferInstance
  ambientHom i := by
    intro x y p q
    letI := simple i
    exact (SimplyConnectedSpace.paths_homotopic p q).map ⟨Subtype.val,continuous_subtypeVal⟩

variable {X G : Type*} [TopologicalSpace X] [Group G] {o x y : X}
  (D : Neighborhoods X) (a : ∀ x : X, Path o x) (ρ : FundamentalGroup X o →* G)

def Neighborhoods.center (i : D.Index) : D.U i := by
  letI := D.pathConnected i
  exact Classical.choice (PathConnectedSpace.nonempty (X:=D.U i))

def Neighborhoods.inside (i : D.Index) (x : D.U i) : Path (D.center i) x := by
  letI := D.pathConnected i
  exact PathConnectedSpace.somePath _ _

def Neighborhoods.toPoint (i : D.Index) (x : D.U i) : Path (D.center i).val x.val :=
  (D.inside i x).map continuous_subtypeVal

private def liftedPath {U : Set X} (p : Path x y) (h : ∀ t : I, p t ∈ U)
    {hx : x ∈ U} {hy : y ∈ U} : Path (⟨x,hx⟩ : U) ⟨y,hy⟩ where
  toFun t := ⟨p t,h t⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

theorem Neighborhoods.toPoint_hom (i : D.Index) {x y : X} (hx : x ∈ D.U i) (hy : y ∈ D.U i)
    (p : Path x y) (h : ∀ t : I, p t ∈ D.U i) :
    Path.Homotopic ((D.toPoint i ⟨x,hx⟩).trans p) (D.toPoint i ⟨y,hy⟩) := by
  let l : Path (⟨x,hx⟩ : D.U i) ⟨y,hy⟩ := liftedPath p h
  have u := D.ambientHom i ((D.inside i ⟨x,hx⟩).trans l) (D.inside i ⟨y,hy⟩)
  simpa only [Path.map_trans] using! u

def patch (i : D.Index) (x : X) : G := by
  classical
  exact if h : x ∈ D.U i then read a ρ (D.toPoint i ⟨x,h⟩) else 1

theorem patch_on (i : D.Index) (x : X) (h : x ∈ D.U i) :
    patch D a ρ i x = read a ρ (D.toPoint i ⟨x,h⟩) := by
  unfold patch
  rw [dite_eq_left h]

theorem patch_along (i : D.Index) {x y : X} (hx : x ∈ D.U i) (hy : y ∈ D.U i)
    (p : Path x y) (h : ∀ t : I, p t ∈ D.U i) :
    patch D a ρ i y = patch D a ρ i x * read a ρ p := by
  rw [patch_on D a ρ i y hy,patch_on D a ρ i x hx,←read_trans]
  exact (read_hom a ρ (D.toPoint_hom i hx hy p h)).symm

variable [LocallyPathConnectedSpace X]

def atlas : Atlas.Charts X G D.Index where
  U := D.U
  op := D.op
  cov := D.covers
  g := patch D a ρ
  trans i j x hx hy := by
    have h : D.U i ∩ D.U j ∈ 𝓝 x := ((D.op i).inter (D.op j)).mem_nhds ⟨hx,hy⟩
    obtain ⟨W,⟨nh,pc⟩,le⟩ := (path_connected_basis x).mem_iff.mp h
    filter_upwards [nh] with y hW
    let l := pc.joinedIn x (mem_of_mem_nhds nh) y hW
    let p := l.somePath
    have u (t : I) : p t ∈ D.U i ∩ D.U j := le (l.somePath_mem t)
    rw [patch_along D a ρ i hx (le hW).1 p (fun t => (u t).1),
      patch_along D a ρ j hy (le hW).2 p (fun t => (u t).2)]
    group

theorem atlas_val (i : D.Index) (p : Path x y) (h : ∀ t : I, p t ∈ D.U i) :
    (atlas D a ρ).val i x y = read a ρ p := by
  have hx : x ∈ D.U i := by simpa only [p.source] using! h 0
  have hy : y ∈ D.U i := by simpa only [p.target] using! h 1
  change (patch D a ρ i x)⁻¹ * patch D a ρ i y = _
  rw [patch_along D a ρ i hx hy p h]
  group

end LeanK6.PeriodMaps.Atlas.Realize
end

/-!
The finite-subdivision transport of the atlas agrees with the prescribed path-groupoid
transport.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Atlas.Realize
open LeanK6.PeriodMaps.Atlas.PathClasses
open Set Filter Topology
open scoped unitInterval
set_option maxHeartbeats 1300000
set_option maxRecDepth 4950
set_option synthInstance.maxHeartbeats 175000
set_option linter.unusedSectionVars false

private def intervalSegment (a b : I) : Path a b where
  toFun t := ⟨(1-t.val)*a.val+t.val*b.val,by
    simpa only [smul_eq_mul] using!
      (convex_Icc (0:ℝ) 1) a.property b.property
        (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)⟩
  continuous_toFun := ((continuous_const.sub continuous_subtypeVal).mul continuous_const |>.add
    (continuous_subtypeVal.mul continuous_const)).subtype_mk _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

private theorem segment_inside {a b : I} (h : a ≤ b) (t : I) :
    intervalSegment a b t ∈ Icc a b := by
  have l : (a:ℝ) ≤ b := h
  have h₁ := mul_nonneg t.property.1 (sub_nonneg.mpr l)
  have h₂ := mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr l)
  exact ⟨by change a.val ≤ (1-t.val)*a.val+t.val*b.val; nlinarith,
    by change (1-t.val)*a.val+t.val*b.val ≤ b.val; nlinarith⟩

variable {X G : Type*} [TopologicalSpace X] [Group G] {o x y : X}
  (D : Neighborhoods X) (a : ∀ x : X, Path o x) (ρ : FundamentalGroup X o →* G)

private def chunk (p : Path x y) (a b : I) : Path (p a) (p b) :=
  (intervalSegment a b).map p.continuous

private theorem chunk_concat (p : Path x y) (a b c : I) :
    Path.Homotopic ((chunk p a b).trans (chunk p b c)) (chunk p a c) := by
  letI : ContractibleSpace I := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  have h := SimplyConnectedSpace.paths_homotopic
    ((intervalSegment a b).trans (intervalSegment b c)) (intervalSegment a c)
  simpa only [chunk,Path.map_trans] using! h.map p.toContinuousMap

private theorem chunk_full (p : Path x y) :
    (chunk p 0 1).cast p.source.symm p.target.symm = p := by
  apply Path.ext
  funext t
  change p (intervalSegment 0 1 t) = p t
  congr 1
  apply Subtype.ext
  change (1-t.val)*0+t.val*1=t.val
  ring

variable [LocallyPathConnectedSpace X]

private theorem transit_transport (p : Path x y) {u v : I} {g : G}
    (h : (atlas D a ρ).Transit p u v g) : g = read a ρ (chunk p u v) := by
  induction h with
  | @piece i u v le ins =>
    exact atlas_val D a ρ i (chunk p u v) (fun t => ins _ (segment_inside le t))
  | @join u b v g h h₁ h₂ ih₁ ih₂ =>
    rw [ih₁,ih₂,←read_trans]
    exact read_hom a ρ (chunk_concat p u b v)

theorem atlas_transport (p : Path x y) : (atlas D a ρ).T p = read a ρ p := by
  rw [transit_transport D a ρ p ((atlas D a ρ).reads p)]
  have e := read_cast a ρ (chunk p 0 1) p.source.symm p.target.symm
  rw [chunk_full] at e
  exact e.symm

theorem atlas_holonomy (ha : a o = Path.refl o) :
    (atlas D a ρ).holonomy o = ρ := by
  ext g
  obtain ⟨p,rfl⟩ := PathClasses.onto g
  rw [Charts.holonomy_loop,atlas_transport D a ρ,read_base a ρ ha]

theorem prescribed_holonomy [PathConnectedSpace X] :
    ∃ A : Atlas.Charts X G D.Index, A.holonomy o = ρ :=
  ⟨atlas D (access o) ρ,atlas_holonomy D (access o) ρ (access_base o)⟩

end LeanK6.PeriodMaps.Atlas.Realize
end
