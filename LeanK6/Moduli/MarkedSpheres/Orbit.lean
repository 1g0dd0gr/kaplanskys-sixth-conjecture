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

public import LeanK6.Moduli.MarkedSpheres.Action

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

variable {C : Tree m} {S : Cluster m} {a b i j k : Fin m}

def Component.ratio (B D : Component C S r) (f : C.Fork S i j) : Phase r :=
  ⟨Units.mk0 _ (div_ne_zero (D.nonzero f) (B.nonzero f)),by
    refine (mem_rootsOfUnity' r _).mpr ?_
    have he : D.w i j ^ r = B.w i j ^ r :=
      mul_left_cancel₀ (sign i j).ne_zero ((D.pos _ f.left _ f.right).trans (B.pos _ f.left _ f.right).symm)
    rw [Units.val_mk0,div_pow,he,div_self (pow_ne_zero r (B.nonzero f))]⟩

namespace Branches
variable (B D : Branches C r)

def change : Gauge m r := ⟨fun i j => if h : i ≠ j then
    (B _ (C.fork h).vertex).ratio (D _ (C.fork h).vertex) (C.fork h)
  else 1,by
    intro i j
    by_cases h : i = j
    · rw [h]
    simp only [dite_eq_left (show i ≠ j from h),dite_eq_left (Ne.symm h)]
    apply Subtype.ext
    apply Units.ext
    rw [Component.ratio,Component.ratio,Units.val_mk0,Units.val_mk0]
    have e (W : Branches C r) : (W _ (C.fork h).vertex).w i j =
        (W _ (C.fork (Ne.symm h)).vertex).w j i := by
      rw [Component.symm]
      exact congrArg (fun s : ↥C.vertices => (W s.val s.property).w j i)
        (show (⟨_,(C.fork h).vertex⟩ : ↥C.vertices) = ⟨_,(C.fork (Ne.symm h)).vertex⟩ from
          Subtype.ext (C.join_symm i j))
    rw [e B,e D]⟩

theorem change_val (f : C.Fork S i j) :
    ((change B D).val i j).val.val = (D S f.vertex).w i j / (B S f.vertex).w i j := by
  have he := f.join_eq
  subst S
  simp only [change,dite_eq_left f.ne,Component.ratio,Units.val_mk0]

variable [NeZero r]

theorem transport (f : C.Fork S i j) (hk : k ∈ S) :
    ((change B D).val i k).val.val * (B S f.vertex).w i k = (D S f.vertex).w i k := by
  rcases ne_or_eq (C.point S i) (C.point S k) with ne|eq
  · have g : C.Fork S i k := ⟨f.vertex,f.left,hk,ne⟩
    rw [change_val B D g,div_mul_cancel₀ _ ((B _ _).nonzero g)]
  rw [(B _ _).vanishes f.left hk eq,(D _ _).vanishes f.left hk eq,mul_zero]

theorem change_action : move (change B D) (coord B) = coord D := by
  funext i k j
  by_cases h : i = j
  · subst j
    simp [move,coord]
  have f := C.fork h
  rw [move,formula B f,formula D f]
  by_cases hk : k ∈ C.join i j
  · rw [ite_eq_left hk,ite_eq_left hk,scale_coe,OnePoint.coe_eq_coe,Units.val_div_eq_div_val,
      div_mul_div_comm,transport B D f hk,transport B D f f.right]
  rw [ite_eq_right hk,ite_eq_right hk,scale_infty]

theorem realize : ∃ x : Stable m r, x.val = coord B ∧ project x = C.coord := by
  obtain ⟨p,hp⟩ := C.exists_stable r
  obtain ⟨A,hA⟩ := exists_coord hp
  refine ⟨rotate (change A B) p,?_,(project_rotate _ _).trans hp⟩
  change move _ p.val = _
  rw [hA,change_action]

theorem projected {x : Stable m r} (h : x.val = coord B) : project x = C.coord := by
  obtain ⟨y,hy,hp⟩ := realize B
  exact (congrArg project (Subtype.ext (h.trans hy.symm))).trans hp

end Branches

theorem orbit_iff [NeZero r] {x y : Stable m r} :
    (∃ g : Gauge m r, rotate g x = y) ↔ forget x = forget y := by
  rw [same_curve]
  constructor
  · rintro ⟨g,rfl⟩
    exact (project_rotate _ _).symm
  intro h
  have e := (reconstruct_coord x).symm
  obtain ⟨B,hB⟩ := Branches.exists_coord e
  obtain ⟨D,hD⟩ := Branches.exists_coord (h.symm.trans e)
  refine ⟨Branches.change B D,Subtype.ext ?_⟩
  change move _ x.val = y.val
  rw [hB,hD,Branches.change_action]

end LeanK6.Divisibility.Moduli
end
