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

public import LeanK6.Rigidity.AnnularTwists.FrameIndex
public import LeanK6.Rigidity.AnnularTwists.CommonIndex
public import LeanK6.Rigidity.AnnularTwists.Sign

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

open LeanK6.PeriodMaps.Atlas
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open Rotate Latitude

variable {m : ℕ} {x : Ordered m} {F : Ambient}

theorem Collar.framed_turn (A : Collar) (hm : 0 < m)
    (hx : A.Avoids x) (hf : Smooth.Diffeo F) (hs : A.Supported F) :
    ∃ (p : Path x x) (S : Finset (Fin m)) (a : ℝ) (_ : 0 < a)
      (z : Cell (regions S 0 a)) (c : Path x.1 z.val) (j : ℤ),
      Pushed F p ∧
      readOrdered (p.map continuous_fst) =
        readOrdered c * (readOrdered (rigid S 0 z)) ^ j * (readOrdered c)⁻¹ ∧
      (∀ i, countFrame p i = if i ∈ S then j else 0) ∧
      Situated A x S ∧ (A.Dehn F → j = 1 ∨ j = -1) := by
  obtain ⟨T,y,hT,hxy,left,right⟩ := A.normalize hx
  obtain ⟨p,hp⟩ := hxy.push_of_diffeo hm hT
  obtain ⟨o,hy⟩ := A.transport hs hx hxy left right
  let f := o.restriction ((hT.comp hf).comp hT.inv)
  have u : Clear (T '' A.free) y := ⟨o.opened,fun i => (hy i).1,fun i => (hy i).2.1⟩
  obtain ⟨a,b,h⟩ := o.zone
  obtain ⟨Q,hq,hQ⟩ := f.bounds h
  let D : Distortion o.plane Q := ⟨hq,hQ⟩
  obtain ⟨z,c,j,e,hj⟩ := f.read_positions o h D hy u
  have he := Polar.common_index f h D e
  refine ⟨_,_,_,h.positive,z,(p.map continuous_fst).trans c,j,
    pullback hp (f.pushed u o.pole_fixed (finitePart_eq _ _)),?_,?_,A.situated hxy left right hy,?_⟩
  · rw [Path.map_trans,Path.map_trans,← Path.map_symm,readOrdered_trans,readOrdered_trans,
      readOrdered_symm,readOrdered_trans,hj,mul_inv_rev]
    simp only [mul_assoc]
  · intro i
    rw [countFrame_return,← he]
    exact f.trail_index h D hy u i
  intro hd
  obtain ⟨q,hc⟩ := Polar.coordinates right
  obtain ⟨χ,k⟩ := Polar.action hd hc o
  have s := k.turn hc left right f h D o.opened o.zero
  have t := core_primitive A T left right q hc
  change Polar.turn o.plane _ = _ ∨ Polar.turn o.plane _ = _ at s
  unfold Polar.ring at s
  dsimp only at t
  omega

variable {α : Type*} (p : List α) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))

include h y

theorem supported_cut (f : framedHomeos p) (A : Collar)
    (hx : A.Avoids (Start p)) (hs : A.Supported f.val) :
    ∃ (B : LabeledCut p.length) (j : ℤ),
      classOf p f = (cutClass p B)^j ∧ Situated A (Start p) B.side ∧
      (A.Dehn f.val → j = 1 ∨ j = -1) := by
  obtain ⟨a,S,_,ha,z,c,j,hp,he,hf,hsit,hj⟩ := A.framed_turn (by omega : 0 < p.length) hx
    f.property.1 hs
  obtain ⟨B,hB,hb⟩ := cut_read p a ha z c j he
  have eq : readLoop p a = motionLift p (B.motion ^ (-j)) :=
    loop_motion p a _ hb (positioned_group B j (by rw [hB]; exact hf))
  refine ⟨B,-j,?_,by rwa [hB],fun hd => ?_⟩
  · rw [loop_class p h y hp,eq,map_zpow,map_zpow,image_cut]
  have k := hj hd
  omega

theorem along_cut (f : framedHomeos p) (A : Collar)
    (hx : A.Avoids (Start p)) (hd : A.Dehn f.val) :
    ∃ B : LabeledCut p.length, Situated A (Start p) B.side ∧
      (classOf p f = cutClass p B ∨ classOf p f = (cutClass p B)⁻¹) := by
  obtain ⟨B,j,hb,hc,hj⟩ := supported_cut p h y f A hx hd.1
  refine ⟨B,hc,?_⟩
  rcases hj hd with rfl|rfl
  · exact Or.inl (hb.trans (zpow_one _))
  exact Or.inr (hb.trans (zpow_neg_one _))

theorem annular_cut (t : SphereClasses p) (ht : t ∈ annularClasses p) :
    ∃ B : LabeledCut p.length, t = cutClass p B ∨ t = (cutClass p B)⁻¹ := by
  obtain ⟨f,A,hx,hd,rfl⟩ := ht
  obtain ⟨B,_,e⟩ := along_cut p h y f A hx hd
  exact ⟨B,e⟩

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
