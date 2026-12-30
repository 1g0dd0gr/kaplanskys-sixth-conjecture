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

public import LeanK6.Moduli.Stacks.Uniformization.Separate

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Uniformization
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open Set Filter Topology Metric
open scoped Classical unitInterval ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000
variable {A B C : Orbifold.Atlas} {o x y z : A.Orb} {b : B.Orb}

open Elliptic
open scoped RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

namespace Normal
variable (D : Normal A)

theorem translate_to (p : o ⟶ x) (q : o ⟶ y) (a : A.point x ⟶ A.point y) :
    ∃ g : o ⟶ o, g • arrive p = arrive q := by
  refine ⟨q ≫ inv (A.jump a) ≫ inv p,?_⟩
  rw [translate_arrive]
  refine (same_iff _ _).mpr ⟨a,?_⟩
  simp only [Category.assoc,IsIso.inv_hom_id,Category.comp_id]

theorem image_coord (u : A.Obj) (S : Set D.E) (h : S ⊆ ball 0 (D.r u)) (k : IsOpen S) :
    IsOpen (D.c u '' S) := by
  let V := ball (0 : D.E) (D.r u)
  have e : D.c u '' S = V.domRestrict (D.c u) '' ((Subtype.val : V → D.E) ⁻¹' S) := by
    ext x
    exact ⟨fun ⟨z,hz,he⟩ => ⟨⟨z,h hz⟩,hz,he⟩,fun ⟨z,hz,he⟩ => ⟨z,hz,he⟩⟩
  rw [e]
  exact (D.embedding u).isOpenMap _ (k.preimage continuous_subtypeVal)

theorem cocompact (o : A.Orb) : letI := D.top o
    ∃ K : Set (Sheet o), IsCompact K ∧ ∀ u, ∃ g : o ⟶ o, g • u ∈ K := by
  let _ := D.top o
  obtain ⟨K,hK,hc⟩ := D.compact
  let ρ (x : A.Obj) := D.r x / 2
  have small (x : A.Obj) : ρ x < D.r x := half_lt_self (D.pos x)
  let U (x : A.Obj) := D.c x '' ball (0 : D.E) (ρ x)
  have op (x : A.Obj) : IsOpen (U x) :=
    D.image_coord x _ (ball_subset_ball (small x).le) isOpen_ball
  have mem (x : A.Obj) : x ∈ U x := ⟨0,mem_ball_self (half_pos (D.pos _)),D.centre x⟩
  obtain ⟨s,sub⟩ := hK.elim_finite_subcover U op (fun x _ => mem_iUnion.mpr ⟨x,mem x⟩)
  let W (x : A.Obj) := if h : Nonempty (o ⟶ A.vertex x) then
    D.axis h.some '' closedBall 0 (ρ x) else ∅
  have comp (x : A.Obj) : IsCompact (W x) := by
    dsimp only [W]
    split
    · exact (isCompact_closedBall (0 : D.E) _).image_of_continuousOn
        ((D.continuous _).mono (closedBall_subset_ball (small x)))
    · exact isCompact_empty
  refine ⟨⋃ x ∈ s, W x, s.finite_toSet.isCompact_biUnion (fun i _ => comp i),?_⟩
  intro u
  obtain ⟨⟨x,r⟩,rfl⟩ := arrive_surjective u
  obtain ⟨y,hy,⟨a⟩⟩ := hc (A.point x)
  obtain ⟨i,hi,z,hz,rfl⟩ := mem_iUnion₂.mp (sub hy)
  have path : Nonempty (o ⟶ A.vertex i) := ⟨r ≫ A.jump a ≫ inv (D.leg (A.vertex i) z)⟩
  obtain ⟨g,e⟩ := translate_to r (path.some ≫ D.leg (A.vertex i) z) a
  refine ⟨g,mem_iUnion₂.mpr ⟨i,hi,?_⟩⟩
  dsimp only [W]
  rw [dite_eq_left path]
  exact ⟨z,ball_subset_closedBall hz,e.symm⟩

end Normal

end LeanK6.Divisibility.Uniformization
end

