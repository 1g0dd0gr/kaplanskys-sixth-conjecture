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

public import LeanK6.Rigidity.Cohomology.Sphere.SNCRigidLabels
public import LeanK6.Rigidity.CutMonodromy.ClassPowers

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 7800
set_option maxRecDepth 5600

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval OnePoint

theorem far {U : Set TwoSphere} (hu : IsOpen U) (h : ∞ ∈ U) :
    ∃ R : ℝ, 0 < R ∧ exterior R ⊆ U := by
  obtain ⟨R,hR⟩ := ((OnePoint.isOpen_iff_of_mem h).mp hu).2.isBounded.subset_ball 0
  refine ⟨max R 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro z hz
  cases z using OnePoint.rec with
  | infty => exact h
  | coe z =>
    by_contra hn
    exact (lt_irrefl R) ((le_max_left _ _).trans_lt
      (((exterior_finite _ _).mp hz).trans (mem_ball_zero_iff.mp (hR hn))))

theorem open_component {V : Set TwoSphere} (hv : IsOpen V) (p : TwoSphere) :
    IsOpen (connectedComponentIn V p) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  let e : ℂ → TwoSphere := fun w => Smooth.coordinate z w
  have ct : Continuous e := (Smooth.coordinate z).continuous.comp OnePoint.continuous_coe
  have eq : e 0 = z := Smooth.coordinate_zero z
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp ((hv.preimage ct).mem_nhds
    (show (0 : ℂ) ∈ e ⁻¹' V from (show e 0 ∈ V by rw [eq]; exact connectedComponentIn_subset V p hz)))
  have h0 : z ∈ e '' ball 0 r := ⟨0,mem_ball_self hr,eq⟩
  have op : IsOpen (e '' ball 0 r) := by
    unfold e
    rw [← image_image]
    exact (Smooth.coordinate z).isOpenMap _ (OnePoint.isOpenMap_coe _ isOpen_ball)
  rw [connectedComponentIn_eq hz]
  exact mem_of_superset (op.mem_nhds h0)
    (((isPreconnected_ball (x := (0 : ℂ)) (r := r)).image e ct.continuousOn).subset_connectedComponentIn
      h0 (image_subset_iff.mpr h))

def finitePartOf (U : Set TwoSphere) (F : Set ℂ) : Set ℂ := OnePoint.some ⁻¹' U \ F

theorem local_away {U : Set TwoSphere} (hu : IsOpen U) {p : TwoSphere} (hp : p ∈ U)
    (F : Set ℂ) (hf : F.Finite) :
    ∃ W : Set TwoSphere, IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧ IsPathConnected (finitePartOf W F) := by
  cases p using OnePoint.rec with
  | coe p =>
    obtain ⟨r,hr,e⟩ := Metric.mem_nhds_iff.mp ((hu.preimage OnePoint.continuous_coe).mem_nhds
      (show p ∈ OnePoint.some ⁻¹' U from hp))
    refine ⟨OnePoint.some '' ball p r,OnePoint.isOpenMap_coe _ isOpen_ball,
      mem_image_of_mem _ (mem_ball_self hr),image_subset_iff.mpr e,?_⟩
    rw [finitePartOf,preimage_image_eq _ OnePoint.coe_injective]
    exact Rotate.disk_away p hr F hf
  | infty =>
    obtain ⟨R,hR,h⟩ := far hu hp
    refine ⟨exterior R,exterior_open R,exterior_infty R,h,?_⟩
    have e : OnePoint.some ⁻¹' exterior R = Rotate.exterior 0 R := by
      ext w
      simp only [mem_preimage,exterior_finite,Rotate.exterior,sub_zero,mem_ofPred_eq]
    rw [finitePartOf,e]
    exact Rotate.exterior_away _ hR _ hf

theorem open_away {U : Set TwoSphere} (hu : IsOpen U) (hc : IsConnected U)
    (F : Set ℂ) (hf : F.Finite) : IsPathConnected (finitePartOf U F) := by
  obtain ⟨p,hp⟩ := hc.nonempty
  obtain ⟨W,_,_,w,hw⟩ := local_away hu hp F hf
  obtain ⟨z,hz⟩ := hw.nonempty
  have hz' : z ∈ finitePartOf U F := ⟨w hz.1,hz.2⟩
  let P := JoinedIn (finitePartOf U F) z
  let wall (A : ℂ → Prop) := interior {q : TwoSphere | ∀ t : ℂ, ↑t = q → t ∉ F → A t}
  let B (t : ℂ) := ¬ P t
  have localize (q : TwoSphere) (hq : q ∈ U) :
      q ∈ wall P ∨ q ∈ wall B := by
    obtain ⟨L,op,hqL,hL,hl⟩ := local_away hu hq F hf
    by_cases h : ∃ x ∈ finitePartOf L F, P x
    · obtain ⟨x,hx,px⟩ := h
      left
      apply mem_interior_iff_mem_nhds.mpr
      refine mem_of_superset (op.mem_nhds hqL) ?_
      rintro _ h t rfl ht
      exact px.trans ((hl.joinedIn x hx t ⟨h,ht⟩).mono
        (fun _ hy => ⟨hL hy.1,hy.2⟩))
    · right
      apply mem_interior_iff_mem_nhds.mpr
      refine mem_of_superset (op.mem_nhds hqL) ?_
      rintro _ hq t rfl ht pt
      exact h ⟨t,⟨hq,ht⟩,pt⟩
  have h0 : (z : TwoSphere) ∈ wall P := by
    rcases localize _ hz'.1 with h|h
    · exact h
    · exact (interior_subset h z rfl hz'.2 (JoinedIn.refl hz')).elim
  refine ⟨z,hz',fun y hy => ?_⟩
  rcases localize _ hy.1 with h|h
  · exact interior_subset h y rfl hy.2
  obtain ⟨q,_,ha,hb⟩ := hc.isPreconnected (wall P) (wall B) isOpen_interior isOpen_interior
    (fun q hq => localize q hq) ⟨z,hz'.1,h0⟩ ⟨y,hy.1,h⟩
  obtain ⟨L,_,_,hl,hl'⟩ := local_away
    (show IsOpen (wall P ∩ wall B) from isOpen_interior.inter isOpen_interior)
    ⟨ha,hb⟩ F hf
  obtain ⟨a,ha'⟩ := hl'.nonempty
  obtain ⟨pa,pb⟩ := hl ha'.1
  exact (interior_subset pb a rfl ha'.2 (interior_subset pa a rfl ha'.2)).elim

theorem component_away {V : Set TwoSphere} (hv : IsOpen V) {p : TwoSphere} (hp : p ∈ V)
    (F : Set ℂ) (hf : F.Finite) :
    IsPathConnected (finitePartOf (connectedComponentIn V p) F) :=
  open_away (open_component hv p) (isConnected_connectedComponentIn_iff.mpr hp) F hf

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
