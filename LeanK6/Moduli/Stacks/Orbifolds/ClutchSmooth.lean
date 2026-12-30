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

public import LeanK6.Moduli.Stacks.Orbifolds.ClutchBoundary

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps

namespace LeanK6.Divisibility.Orbifold

universe u v w z

open Harmonic Spheres Moduli
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open scoped CategoryTheory.Prod

variable {m r t s n a : ℕ} [NeZero r] (J : Join t s n a)

open LeanK6.PeriodMaps.Sphere.Geo
open scoped unitInterval

def smoothLift (r : ℕ) [NeZero r] {x y : Univ m} (b : Disk m) (γ : Path x (b • y)) :
    Path (Labelled.param r x) (b • Labelled.param r y) :=
  (γ.map Labelled.param_continuous).cast rfl (Labelled.param_smul b y).symm

theorem smooth_lift_proj {x y : Univ m} (b : Disk m) (γ : Path x (b • y)) (u : I) :
    (smoothLift r b γ u).proj = ((γ u).roots r).toStable :=
  Labelled.param_proj (γ u)

def smoothSegment (r : ℕ) [NeZero r] {x y : Univ m} (b : Disk m) (γ : Path x (b • y)) :
    rootPoint (Labelled.param r x).proj ⟶ rootPoint (b • Labelled.param r y).proj :=
  rootSegment ((Path.Homotopic.Quotient.mk (smoothLift r b γ)).map (rootForget m r))

theorem smooth_segment_label (hm : 2 ≤ m) {x y : Univ m} (b : Disk m) (γ : Path x (b • y)) :
    root_paths hm (Labelled.param r x) (b • Labelled.param r y) (smoothSegment r b γ) = 1 :=
  root_segment_one hm ⟦smoothLift r b γ⟧

def smoothMotion (r : ℕ) [NeZero r] {x y : Univ m} (w : Motion m) (γ : Path x (w.1.val • y)) :
    rootPoint (Labelled.param r x).proj ⟶ rootPoint (Labelled.param r y).proj :=
  smoothSegment r w.1.val γ ≫
    rootJump (turns m r (QuotientGroup.mk' _ w))
      ((rotate_turns _ (Labelled.param r y)).trans
        (congrArg Bundle.TotalSpace.proj (Labelled.motion_smul w _)))

theorem smooth_motion_label (hm : 2 ≤ m) {x y : Univ m} (w : Motion m)
    (γ : Path x (w.1.val • y)) :
    root_paths hm (Labelled.param r x) (Labelled.param r y) (smoothMotion r w γ) =
      QuotientGroup.mk' _ w := by
  rw [smoothMotion,root_paths_comp hm _ (w.1.val • Labelled.param r y),
    smooth_segment_label,root_jump hm _ (Labelled.motion_smul w (Labelled.param r y)),one_mul]

theorem all_smooth_paths (hm : 2 ≤ m) (x y : Univ m)
    (u : rootPoint (Labelled.param r x).proj ⟶ rootPoint (Labelled.param r y).proj) :
    ∃ (w : Motion m) (γ : Path x (w.1.val • y)), smoothMotion r w γ = u := by
  obtain ⟨w,hw⟩ := QuotientGroup.mk'_surjective _ (root_paths hm (Labelled.param r x) (Labelled.param r y) u)
  refine ⟨w,PathConnectedSpace.somePath _ _,(root_paths hm _ _).injective ?_⟩
  exact (smooth_motion_label hm w _).trans hw

theorem smooth_paths_iff (r : ℕ) [NeZero r] (hm : 2 ≤ m) {x y : Univ m}
    (w w' : Motion m) (γ : Path x (w.1.val • y)) (δ : Path x (w'.1.val • y)) :
    smoothMotion r w γ = smoothMotion r w' δ ↔
      w⁻¹ * w' ∈ OrderedPowers.colored (turning m) r := by
  rw [← (root_paths hm (Labelled.param r x) (Labelled.param r y)).injective.eq_iff,
    smooth_motion_label,smooth_motion_label]
  exact QuotientGroup.eq

theorem smooth_exchange (hm : 2 ≤ m) (x : Univ m) (e : Edge m) (γ : Path x (gen m e.i • x)) :
    smoothSegment r (gen m e.i) γ = exchangePath hm e (Labelled.param r x) := by
  apply (root_paths hm (Labelled.param r x) (gen m e.i • Labelled.param r x)).injective
  rw [smooth_segment_label]
  unfold exchangePath
  exact (root_segment_one hm _).symm

theorem smooth_exchange_square (hm : 2 ≤ m) (x : Univ m) (e : Edge m)
    (γ : Path x (gen m e.i • x)) :
    root_loops hm (Labelled.param r x)
      (smoothSegment r (gen m e.i) γ ≫ (exchange r e).map (smoothSegment r (gen m e.i) γ) ≫
        doubleClosing e (Labelled.param r x).proj) = doubleMotion r e := by
  rw [smooth_exchange hm,exchange_square]

theorem smooth_clutch (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)
    {x x' : Univ t} {y y' : Univ s} (g : Motion t) (h : Motion s)
    (γ : Path x (g.1.val • x')) (δ : Path y (h.1.val • y')) :
    graftPaths J hn (Labelled.param r x) (Labelled.param r x')
      (Labelled.param r y) (Labelled.param r y')
      ((rootClutch J r).induced.map (smoothMotion r g γ ×ₘ smoothMotion r h δ)) =
        clutchHom r J.sum J.mark J.one (QuotientGroup.mk' _ g,QuotientGroup.mk' _ h) := by
  rw [graft_paths J ht hs,smooth_motion_label,smooth_motion_label]

theorem parametrized_lift (p : Labelled m r) (u : Roots m r) (h : p.proj = u.toStable) :
    ∃ x : Univ m, x.roots r = u ∧ Labelled.param r x = p := by
  have mem : u.toStable ∈ p.patch.V := h ▸ p.mem_patch
  obtain ⟨b,hb,hp⟩ := p.patch.marked u mem
  let x : Univ m := Univ.mk u.conf b (by
    have k := hp.rank_one
    rw [Roots.rank_smul,map_inv,inv_mul_eq_one] at k
    exact k)
  have hl : x.label = b := Univ.label_mk _
  have hr : x.roots r = u := x.roots_eq (by rw [hl]; exact hp) fun _ _ => rfl
  exact ⟨x,hr,Labelled.param_eq (by rw [hr]; exact h) (by rw [hr,hl,hb])⟩

theorem parametrized_root (y : Stable m r) (hy : ∃ u : Roots m r, u.toStable = y) :
    ∃ x : Univ m, (Labelled.param r x).proj = y := by
  obtain ⟨u,rfl⟩ := hy
  obtain ⟨p,h⟩ := labelled_surj u.toStable
  obtain ⟨x,_,e⟩ := parametrized_lift p u h
  exact ⟨x,(congrArg Bundle.TotalSpace.proj e).trans h⟩

theorem smooth_arrow (hm : 2 ≤ m) {a b : Stable m r}
    (ha : ∃ s : Roots m r, s.toStable = a) (hb : ∃ s : Roots m r, s.toStable = b)
    (u : rootPoint a ⟶ rootPoint b) :
    ∃ (g : Gauge m r) (γ : Path a (rotate g b)),
      (∀ t, ∃ s : Roots m r, s.toStable = γ t) ∧
      rootSegment ⟦γ⟧ ≫ rootJump g rfl = u := by
  obtain ⟨x,rfl⟩ := parametrized_root a ha
  obtain ⟨y,rfl⟩ := parametrized_root b hb
  obtain ⟨w,γ,rfl⟩ := all_smooth_paths hm x y u
  let g := turns m r (QuotientGroup.mk' _ w)
  let δ := (smoothLift r w.1.val γ).map Labelled.continuous_proj
  have h : rotate g (Labelled.param r y).proj = (w.1.val • Labelled.param r y).proj :=
    (rotate_turns _ (Labelled.param r y)).trans
      (congrArg Bundle.TotalSpace.proj (Labelled.motion_smul w _))
  refine ⟨g,δ.cast rfl h,fun t => ⟨(γ t).roots r,(smooth_lift_proj w.1.val γ t).symm⟩,?_⟩
  have k := root_path_cast g ((Path.Homotopic.Quotient.mk δ).cast rfl h) h.symm
  rw [Path.Homotopic.Quotient.cast_cast,
    Path.Homotopic.Quotient.cast_rfl_rfl] at k
  exact k.symm

def configurationTrack {x y : Univ m} (γ : Path x y) : Path (q x.proj) (q y.proj) :=
  (γ.map Univ.continuous_proj).map (full m).cont

theorem configuration_transport {x y : Univ m} (γ : Path x y) :
    (Sheet.atlas m).T (configurationTrack γ) = x.label⁻¹ * y.label := by
  have h : (Spheres.crossing m).Flat (fun t => (γ t).proj) (fun t => (γ t).label) :=
    fun t => (γ.continuous.tendsto t).eventually (Univ.label_near (γ t))
  have k := transit_flat (Univ.continuous_proj.comp γ.continuous) h
    ((Sheet.atlas m).reads (configurationTrack γ))
  simpa only [γ.source,γ.target] using k

theorem smooth_braid (b : Disk m) (γ : Path (Univ.base m) (b • Univ.base m)) :
    (Sheet.atlas m).T (configurationTrack γ) = b := by
  rw [configuration_transport,Univ.smul_label,show (Univ.base m).label = 1 from
    Univ.label_mk _,inv_one,one_mul,mul_one]

theorem positive_exchange (r : ℕ) [NeZero r] (hm : 2 ≤ m) (e : Edge m) :
    ∃ γ : Path (Univ.base m) (gen m e.i • Univ.base m),
      (Sheet.atlas m).T (configurationTrack γ) = gen m e.i ∧
      smoothSegment r (gen m e.i) γ = exchangePath hm e (Labelled.param r (Univ.base m)) :=
  ⟨PathConnectedSpace.somePath _ _,smooth_braid _ _,smooth_exchange hm _ _ _⟩

end LeanK6.Divisibility.Orbifold
end
