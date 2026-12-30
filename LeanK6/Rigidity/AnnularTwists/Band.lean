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

public import LeanK6.Rigidity.AnnularTwists.Reach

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

theorem reaches_edge {B V : Set TwoSphere} (hb : IsClosed B)
    (hn : B.Nonempty) (hv : IsOpen V) (cov : ∀ q, q ∈ interior B ∨ q ∈ V)
    {p : TwoSphere} (hp : p ∉ B) :
    ∃ q ∈ connectedComponentIn V p, q ∈ B ∧ q ∉ interior B := by
  have hp' := (cov p).resolve_left (fun h => hp (interior_subset h))
  let C := connectedComponentIn V p
  let A := C ∩ Bᶜ
  have ha : IsOpen A := (open_component hv p).inter hb.isOpen_compl
  by_contra e
  have closed : IsClosed A := by
    apply isClosed_of_closure_subset
    intro q hq
    have hi : q ∉ interior B := by
      intro h
      obtain ⟨y,hy,_,hy'⟩ := mem_closure_iff.mp hq _ isOpen_interior h
      exact hy' (interior_subset hy)
    have h := (cov q).resolve_left hi
    obtain ⟨z,hz,hz',_⟩ := mem_closure_iff.mp hq _ (open_component hv q) (mem_connectedComponentIn h)
    have qc : q ∈ C := by
      change q ∈ connectedComponentIn V p
      rw [connectedComponentIn_eq hz',← connectedComponentIn_eq hz]
      exact mem_connectedComponentIn h
    exact ⟨qc,fun hq' => e ⟨q,qc,hq',hi⟩⟩
  have he : A = univ := IsClopen.eq_univ ⟨closed,ha⟩ ⟨p,mem_connectedComponentIn hp',hp⟩
  obtain ⟨q,hq⟩ := hn
  exact (show q ∈ A by rw [he]; exact mem_univ q).2 hq

def shell : Set ℂ := {z | ‖z‖ ≤ 4 ∧ 1/2 ≤ ‖z‖}
def band : Set ℂ := {z | ‖z‖ ≤ 2 ∧ 1 ≤ ‖z‖}
def middle : Set ℂ := {z | ‖z‖ < 4 ∧ 1/2 < ‖z‖}

structure Collar where
  point : ℂ → TwoSphere
  inj : InjOn point shell
  cont : ContinuousOn point shell
  opened : IsOpen (point '' middle)

namespace Collar

variable (A : Collar)

def free : Set TwoSphere := (A.point '' band)ᶜ

theorem shell_compact : IsCompact shell := by
  have h : shell = closedBall 0 4 ∩ {z : ℂ | 1/2 ≤ ‖z‖} := by
    ext z
    simp only [shell,mem_inter_iff,mem_closedBall,dist_zero_right,mem_ofPred_eq]
  rw [h]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)

theorem band_compact : IsCompact band := by
  have h : band = closedBall 0 2 ∩ {z : ℂ | 1 ≤ ‖z‖} := by
    ext z
    simp only [band,mem_inter_iff,mem_closedBall,dist_zero_right,mem_ofPred_eq]
  rw [h]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)

theorem band_middle : band ⊆ middle := fun _ h => ⟨h.1.trans_lt (by norm_num),
  lt_of_lt_of_le (by norm_num) h.2⟩

theorem middle_shell : middle ⊆ shell := fun _ h => ⟨h.1.le,h.2.le⟩

theorem band_shell : band ⊆ shell := band_middle.trans middle_shell

theorem open_free : IsOpen A.free :=
  (band_compact.image_of_continuousOn (A.cont.mono band_shell)).isClosed.isOpen_compl

theorem large : IsClosed (A.point '' shell) :=
  (shell_compact.image_of_continuousOn A.cont).isClosed

theorem cover (q : TwoSphere) : q ∈ interior (A.point '' shell) ∨ q ∈ A.free := by
  by_cases hs : q ∈ A.point '' band
  · exact .inl (interior_maximal (image_mono middle_shell) A.opened (image_mono band_middle hs))
  · exact .inr hs

end Collar

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
