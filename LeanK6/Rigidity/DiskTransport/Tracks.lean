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

public import LeanK6.Rigidity.DiskTransport.Family
public import LeanK6.Rigidity.BoundaryForms.Filling

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms
open Cochain Canonical Moduli Elliptic Topology Filter
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open scoped CategoryTheory.Prod

namespace Slots
open LeanK6.PeriodMaps.Family LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open Unpack InvariantIntegral TensorProduct Module

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J] {ι : Type} [DecidableEq ι]
  (C : ι → Label ℂ J) (T : Crossing ℂ J)

local notation "P" => pieces C T
local notation "R" => rows C T
local notation "U" => fun p => Label.X (wordOf C p)
local notation "F" => joinRows C T

theorem moves_trans (m : ℕ) (i : (P m).index)
    {f g : (P m).leaf i ≃ₗ[ℂ] (P m).leaf i}
    (hf : f ∈ (P m).moves i i) (hg : g ∈ (P m).moves i i) :
    f.trans g ∈ (P m).moves i i := by
  induction m with
  | zero => exact Walk.cat hf hg
  | succ m ih =>
    obtain ⟨p,i⟩ := i
    obtain ⟨a,ha,b,hb,rfl⟩ := hf
    obtain ⟨c,hc,d,hd,rfl⟩ := hg
    refine ⟨a.trans c,Walk.cat ha hc,b.trans d,ih i hb hd,?_⟩
    rw [TensorProduct.congr_trans]

theorem moves_inv (m : ℕ) (i : (P m).index)
    {f : (P m).leaf i ≃ₗ[ℂ] (P m).leaf i} (hf : f ∈ (P m).moves i i) :
    f.symm ∈ (P m).moves i i := by
  induction m with
  | zero => exact Walk.inv hf
  | succ m ih =>
    obtain ⟨p,i⟩ := i
    obtain ⟨a,ha,b,hb,rfl⟩ := hf
    exact ⟨a.symm,Walk.inv ha,b.symm,ih i hb,rfl⟩

omit [DecidableEq ι] in
theorem disk_turn (p : List ι) (a l : ℕ) :
    ∃ f : U p ≃ₗ[ℂ] U p, Tracks C T (twist p.length a l) f ∧ Walk C T f := by
  obtain ⟨f,hf,h,_⟩ := track_exists C T (twist p.length a l) (p:=p) (q:=p) rfl
    (ordered_le p (twist_pure p.length a l))
  exact ⟨f,hf,h⟩

theorem inside_turn (m : ℕ) (i : (P m).index) (a l : ℕ)
    (h : Inside (cut C T m i) (m+1) a (a+l)) :
    ∃ (f : (P m).leaf i ≃ₗ[ℂ] (P m).leaf i) (w : U (R m i) ≃ₗ[ℂ] U (R m i)),
      f ∈ (P m).moves i i ∧ Tracks C T (twist (R m i).length a l) w ∧
      ∀ x, w (F m i x) = F m i (f x) := by
  induction m generalizing a with
  | zero =>
    obtain ⟨f,hf,hg⟩ := disk_turn C T i a l
    exact ⟨f,f,hg,hf,fun _ => rfl⟩
  | succ m ih =>
    obtain ⟨p,i⟩ := i
    change List ι at p
    obtain ⟨j,hj,ha,hb⟩ := h
    cases j with
    | zero =>
      change a+l ≤ p.length + cut C T m i 0 at hb
      rw [cut_zero,Nat.add_zero] at hb
      obtain ⟨f,hf,hg⟩ := disk_turn C T p a l
      refine ⟨TensorProduct.congr f (LinearEquiv.refl ℂ _),
        mapJoin C f (LinearEquiv.refl ℂ (U (R m i))),⟨f,hg,_,(P m).stay i,rfl⟩,
        hf.postTwist (R m i) hb,?_⟩
      intro z
      change U p ⊗[ℂ] (P m).leaf i at z
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add,hx,hy]
      | tmul x y =>
        exact mapJoin_tmul C f (LinearEquiv.refl ℂ (U (R m i))) x (F m i y)
    | succ j =>
      change p.length + cut C T m i j ≤ a at ha
      change a+l ≤ p.length + cut C T m i (j+1) at hb
      obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show p.length ≤ a by omega)
      obtain ⟨f,w,hf,hw,e⟩ := ih i b ⟨j,by omega,by omega,by omega⟩
      refine ⟨TensorProduct.congr (LinearEquiv.refl ℂ (U p)) f,
        mapJoin C (LinearEquiv.refl ℂ (U p)) w,⟨_,(disk C T).stay p,f,hf,rfl⟩,
        hw.preTwist p,?_⟩
      intro z
      change U p ⊗[ℂ] (P m).leaf i at z
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add,hx,hy]
      | tmul x y =>
        have eg := mapJoin_tmul C (LinearEquiv.refl ℂ (U p)) w x (F m i y)
        rw [e] at eg
        exact eg

end Slots

end LeanK6.Divisibility.RootForms
end
