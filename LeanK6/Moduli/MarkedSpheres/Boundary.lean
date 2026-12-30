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

public import LeanK6.Moduli.MarkedSpheres.Seam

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
namespace Grafted

variable {t s n a : ℕ} (J : Join t s n a)

def boundary : Set (Curves n) := {G | seam J ∈ G.clusters}

theorem has_seam (hs : 2 ≤ s) (C : Curves t) (D : Curves s) :
    clutch J C D ∈ boundary J := by
  obtain ⟨A⟩ := C
  obtain ⟨B⟩ := D
  obtain ⟨G,e⟩ : ∃ G : Tree n, G.classOf = clutch J A.classOf B.classOf :=
    Quotient.exists_rep _
  have h : Grafted J A B G := by
    change G.classOf.coords = _
    rw [e,clutch_coords]
    rfl
  change seam J ∈ (clutch J A.classOf B.classOf).clusters
  rw [← e]
  exact (h.inside (B.top hs)).property

theorem regraft {p : Curves n} (h : p ∈ boundary J) :
    clutch J (Curves.retain (outMap J) p) (Curves.retain (inMap J) p) = p := by
  obtain ⟨G,rfl⟩ : ∃ G : Tree n, G.classOf = p := Quotient.exists_rep p
  apply Curves.injective
  rw [clutch_coords,Curves.retain_coords,Curves.retain_coords]
  change seam J ∈ G.vertices at h
  funext i k j
  dsimp only [Join.ratio]
  by_cases w : i ∈ run n a s ∧ j ∈ run n a s
  · rw [ite_eq_left w]
    by_cases hk : k ∈ run n a s
    · rw [ite_eq_left hk,inMap_eq J w.1,inMap_eq J w.2,inMap_eq J hk]
    rw [ite_eq_right hk]
    by_cases e : i = j
    · rw [ite_eq_left e,e]
      exact (G.coord_diag _ _).symm
    rw [ite_eq_right e]
    have f := G.fork e
    have sub := f.le h ((mem_seam J).mpr w.1) ((mem_seam J).mpr w.2)
    exact ((f.formula k).trans (ite_eq_right (fun x => hk ((mem_seam J).mp (sub x))))).symm
  rw [ite_eq_right w]
  exact (substitute J h w).symm

def splitCurve (hs : 2 ≤ s) : Curves t × Curves s ≃ₜ boundary J where
  toFun p := ⟨_,has_seam J hs p.1 p.2⟩
  invFun p := (Curves.retain (outMap J) p.val,Curves.retain (inMap J) p.val)
  left_inv _ := Prod.ext (out_retain J _ _) (in_retain J _ _)
  right_inv x := Subtype.ext (regraft J x.property)
  continuous_toFun := (clutch_continuous J).subtype_mk _
  continuous_invFun := ((Curves.retain_continuous _).prodMk
    (Curves.retain_continuous _)).comp continuous_subtypeVal

theorem range_eq (hs : 2 ≤ s) :
    Set.range (fun p : Curves t × Curves s => clutch J p.1 p.2) = boundary J :=
  Set.ext fun _ => ⟨fun ⟨_,e⟩ => e ▸ has_seam J hs _ _,fun h => ⟨(_, _),regraft J h⟩⟩

theorem closed_boundary (hs : 2 ≤ s) : IsClosed (boundary J) := by
  rw [← range_eq J hs]
  exact (isCompact_range (clutch_continuous J)).isClosed

theorem boundary_iff [NeZero r] (hs : 2 ≤ s) (w : Labelled n r) :
    forget w.proj ∈ boundary J ↔
    ∃ (p : Labelled t r) (q : Labelled s r) (b : Twisted n r), b • J.glue p q = w := by
  constructor
  · intro h
    obtain ⟨⟨C,D⟩,e⟩ := Set.mem_range.mp (show forget w.proj ∈
      Set.range (fun p : Curves t × Curves s => clutch J p.1 p.2) by rwa [range_eq J hs])
    obtain ⟨p,rfl⟩ := labelled_quotient (r:=r) |>.surjective C
    obtain ⟨q,rfl⟩ := labelled_quotient (r:=r) |>.surjective D
    exact ⟨p,q,(labelled_orbit_iff _ _).mpr ((clutch_forget J _ _).trans e)⟩
  rintro ⟨p,q,b,rfl⟩
  rw [labelled_invariant,clutch_forget]
  exact has_seam J hs _ _

end Grafted

end LeanK6.Divisibility.Moduli
end
