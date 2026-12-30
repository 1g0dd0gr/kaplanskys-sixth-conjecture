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

public import LeanK6.Moduli.Stacks.Orbifolds.ClutchMarking
public import LeanK6.ColoredSpheres.Cabling.Position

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

def exchange (r : ℕ) [NeZero r] (e : Edge m) : (rootAtlas m r).Orb ⥤ (rootAtlas m r).Orb :=
  (rootMarking r (gen m e.i)).induced

omit [NeZero r] in
theorem exchange_labels (e : Edge m) (g : Gauge m r) (i j : Fin m) :
    (markingGauge r (gen m e.i) g).val i j = g.val (e.s i) (e.s j) := by
  change g.val ((positions m (gen m e.i)).symm i) ((positions m (gen m e.i)).symm j) = _
  rw [edge_project e,Edge.s,Equiv.symm_swap]

def doubleMotion (r : ℕ) (e : Edge m) : Twisted m r :=
  QuotientGroup.mk' _ ((⟨gen m e.i ^ 2,gen_sq e.i⟩,1) : Motion m)

theorem double_action (e : Edge m) (p : Labelled m r) :
    doubleMotion r e • p = gen m e.i • (gen m e.i • p) := by
  refine (Labelled.motion_smul ((⟨gen m e.i ^ 2,gen_sq e.i⟩,1) : Motion m) p).trans ?_
  exact (congrArg (fun z : Disk m => z • p) (pow_two (gen m e.i))).trans (mul_smul _ _ _)

theorem double_rotation (e : Edge m) (x : Stable m r) :
    rotate (turns m r (doubleMotion r e)) x = gen m e.i • (gen m e.i • x) := by
  obtain ⟨p,rfl⟩ := labelled_surj x
  rw [rotate_turns,double_action]
  rfl

def doubleClosing (e : Edge m) (x : Stable m r) :
    (exchange r e).obj ((exchange r e).obj (rootPoint x)) ⟶ rootPoint x :=
  rootJump _ (double_rotation e x)

theorem double_label (hm : 2 ≤ m) (e : Edge m) (p : Labelled m r) :
    root_paths hm (gen m e.i • (gen m e.i • p)) p (doubleClosing e p.proj) = doubleMotion r e :=
  root_jump hm (doubleMotion r e) (double_action e p)

theorem double_natural (hm : 2 ≤ m) (e : Edge m) {x y : Stable m r} (u : rootPoint x ⟶ rootPoint y) :
    (exchange r e).map ((exchange r e).map u) ≫ doubleClosing e y = doubleClosing e x ≫ u := by
  obtain ⟨p,rfl⟩ := labelled_surj x
  obtain ⟨q,rfl⟩ := labelled_surj y
  let c := gen m e.i
  apply (root_paths hm (c • (c • p)) q).injective
  rw [root_paths_comp hm (c • (c • p)) (c • (c • q)) q,
    root_paths_comp hm (c • (c • p)) p q,double_label,double_label]
  unfold exchange
  rw [root_marking_paths hm c (c • p) (c • q),root_marking_paths hm c p q]
  have eq (t : Twisted m r) : conjDisk r c (conjDisk r c t) =
      doubleMotion r e * t * (doubleMotion r e)⁻¹ := by
    change ((conjDisk r c).comp (conjDisk r c)) t = _
    rw [← conjDisk_mul,← pow_two]
    exact conjDisk_pure ⟨gen m e.i ^ 2,gen_sq e.i⟩ t
  rw [eq,inv_mul_cancel_right]

def exchangeSquare (r : ℕ) [NeZero r] (hm : 2 ≤ m) (e : Edge m) :
    exchange r e ⋙ exchange r e ≅ 𝟭 (rootAtlas m r).Orb :=
  NatIso.ofComponents (fun x => asIso (doubleClosing e (rootValue x)))
    (fun {x y} p => double_natural hm e (x := rootValue x) (y := rootValue y) p)

theorem exchange_path (hm : 2 ≤ m) (e : Edge m) (p : Labelled m r)
    (u : rootPoint p.proj ⟶ (exchange r e).obj (rootPoint p.proj)) :
    root_loops hm p (u ≫ (exchange r e).map u ≫ doubleClosing e p.proj) =
      root_paths hm p (gen m e.i • p) u * conjDisk r (gen m e.i) (root_paths hm p (gen m e.i • p) u)
        * doubleMotion r e := by
  let c := gen m e.i
  change root_paths hm p p _ = _
  rw [root_paths_comp hm p (c • p) p,root_paths_comp hm (c • p) (c • (c • p)) p,
    double_label]
  unfold exchange
  rw [root_marking_paths hm c p (c • p),mul_assoc]

def exchangePath (hm : 2 ≤ m) (e : Edge m) (p : Labelled m r) :
    rootPoint p.proj ⟶ (exchange r e).obj (rootPoint p.proj) := by
  have : SimplyConnectedSpace (Labelled m r) := labelled_simply_connected hm
  let γ : Path.Homotopic.Quotient p (gen m e.i • p) :=
    ⟦PathConnectedSpace.somePath p (gen m e.i • p)⟧
  exact rootSegment (γ.map (rootForget m r))

theorem exchange_square (hm : 2 ≤ m) (e : Edge m) (p : Labelled m r) :
    root_loops hm p (exchangePath hm e p ≫ (exchange r e).map (exchangePath hm e p) ≫
      doubleClosing e p.proj) = doubleMotion r e := by
  rw [exchange_path]
  unfold exchangePath
  rw [root_segment_one,map_one,one_mul,one_mul]

omit [NeZero r] in
theorem double_motion_frames (e : Edge m) :
    doubleMotion r e * geo r m e.i (e.i+1) * geo r m (e.i+1) (e.i+2) = geo r m e.i (e.i+2) := by
  rw [geo_single,geo_single,doubleMotion,← map_mul,← map_mul]
  refine congrArg (QuotientGroup.mk' _) (Prod.ext (Subtype.ext ?_) ?_)
  · change gen m e.i ^ 2 * 1 * 1 = twist m e.i (e.i+2-e.i)
    rw [mul_one,mul_one,Nat.add_sub_cancel_left,twist_two]
  change 1 * span m e.i (e.i+1) * span m (e.i+1) (e.i+2) = span m e.i (e.i+2)
  rw [one_mul]
  funext k
  rw [Pi.mul_apply]
  unfold span
  split_ifs <;> first | exact mul_one _ | exact one_mul _ | omega

end LeanK6.Divisibility.Orbifold
end
