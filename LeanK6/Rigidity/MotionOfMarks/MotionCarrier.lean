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

public import LeanK6.Rigidity.MotionOfMarks.MotionFamily
public import LeanK6.Rigidity.MotionOfMarks.MotionOrders

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6900
set_option synthInstance.maxHeartbeats 180000

namespace LeanK6.PeriodMaps.Sphere.Geo
open Filter Set Metric Topology
open scoped Classical OnePoint BigOperators Topology unitInterval
open LeanK6.PeriodMaps.Atlas PathClasses
open LeanK6.ColoredSpheres.Braid DiskBraids
open ColoredDisk ColoredDisk.FramedLifts
open Rotate Cluster

namespace Cluster.ExpansionData
variable {J : Type} [Fintype J] {z : J → ℂ → ℂ} {T : ExpansionData z}

namespace StableSections
variable (S : T.StableSections)
  (gl : SphericalChart.StableWitness.Gluing T)
  (A : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card)

def lastComponent (T : ExpansionData z) (A : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card)
    (i : J) : T.Component := ⟨T.terminal A i,(T.terminal_parent A i).active⟩

theorem component_unique (i : J) (D : T.Component) (x : OnePoint ℂ)
    (h : T.centralComponent D x = S.central i) : D = lastComponent T A i := by
  let C := lastComponent T A i
  have e : T.centralCopy D x C = ↑(T.coeff i (T.splitDepth C.val)) := by
    change (T.centralComponent D x).val C = _
    rw [h,S.central_val,ite_eq_left (show i ∈ C.val from T.mem_terminal A i)]
  by_contra n
  have ne : C ≠ D := Ne.symm n
  rw [centralCopy,ite_eq_right ne] at e
  by_cases l : D.val ⊂ C.val
  · rw [dite_eq_left l] at e
    have g := T.childCoeff_inj (T.routeChild_parent l) (T.terminal_parent A i)
      ((OnePoint.coe_injective e).trans ((T.terminal_parent A i).childCoeff_eq
        (Finset.mem_singleton_self i)).symm)
    have u := Finset.card_le_card (T.routeChild_contains l)
    rw [g,Finset.card_singleton] at u
    exact (show ¬2 ≤ 1 by decide) (D.property.1.trans u)
  rw [dite_eq_right l] at e
  exact OnePoint.infty_ne_coe _ e

include gl A in
theorem unique_chart (i : J) :
    ∃! p : T.Component × OnePoint ℂ, T.centralComponent p.1 p.2 = S.central i := by
  have h := gl.special.le (S.central i).property
  obtain ⟨D,x,e⟩ := Set.mem_iUnion.mp h
  have u : T.centralComponent D x = S.central i := Subtype.ext e
  refine ⟨(D,x),u,?_⟩
  rintro ⟨P,y⟩ v
  have d := (S.component_unique A i P y v).trans (S.component_unique A i D x u).symm
  subst P
  exact Prod.ext rfl ((gl.embed D).injective (v.trans u.symm))

def carrier (i : J) := (S.unique_chart gl A i).exists.choose.1

theorem carrier_eq (i : J) : S.carrier gl A i = lastComponent T A i :=
  S.component_unique A i _ _ (S.unique_chart gl A i).exists.choose_spec

def derivativeIn (C : T.Component) (v : J → ℂ → ℂ) (i : J) (t : ℂ) : ℂ :=
  deriv (fun u : ℂ => (z i t + u * v i t - C.property.center t) / t ^ T.splitDepth C.val) 0

def differential (v : J → ℂ → ℂ) (i : J) : ℂ → ℂ :=
  derivativeIn (S.carrier gl A i) v i

def order (v : J → ℂ → ℂ) (i : J) :=
  (meromorphicOrderAt (S.differential gl A v i) 0).untopD 0

theorem differential_eq (v : J → ℂ → ℂ) (i : J) :
    S.differential gl A v i = T.chartTangent A v i := by
  funext t
  rw [differential,S.carrier_eq]
  rfl

variable {A} {v : J → ℂ → ℂ} {L : Mark.FrameLaurent v} (M : T.StableLimit A L)

theorem order_eq : S.order gl A v = M.componentFrames.exp := by
  rw [←M.tangent_order]
  funext i
  rw [order,S.differential_eq]
  rfl

include M in
theorem renormalized (i : J) {t : ℂ} (ht : t ∈ ball (0 : ℂ) M.radius) (nt : t ≠ 0) :
    let C := S.carrier gl A i
    HasDerivAt (fun u : ℂ => (z i t + u * (v i t / t ^ S.order gl A v i) -
      C.property.center t) / t ^ T.splitDepth C.val) (L.factor i t) 0 := by
  rw [S.carrier_eq,S.order_eq gl M]
  exact T.terminal_renormalized_frame A L i
    (ball_subset_ball (le_min M.withinFrame M.withinTaylor) ht) nt

end StableSections

end Cluster.ExpansionData

end LeanK6.PeriodMaps.Sphere.Geo
end
