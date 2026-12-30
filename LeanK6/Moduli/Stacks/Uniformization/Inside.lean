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

public import LeanK6.Moduli.Stacks.Uniformization.Compact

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

abbrev disc (p : A.Obj) := D.c p '' ball 0 (D.r p)

theorem simple (p : A.Obj) : SimplyConnectedSpace (D.disc p) := by
  unfold disc
  let V := ball (0 : D.E) (D.r p)
  have : ContractibleSpace V := (convex_ball (0:D.E) _).contractibleSpace
    ⟨0,mem_ball_self (D.pos _)⟩
  rw [← range_domRestrict]
  have := (D.embedding p).isEmbedding.toHomeomorph.symm.contractibleSpace
  infer_instance

theorem start_cast {a b c : A.Obj} (p : Path b c) (e : a = b) :
    A.segment ⟦p.cast e rfl⟧ = A.jump (eqToHom e) ≫ A.segment ⟦p⟧ := by
  subst a
  rw [eqToHom_refl,A.jump_id,Category.id_comp]
  rfl

theorem local_segment {a : A.Obj} {z : D.E} (hz : z ∈ ball 0 (D.r a))
    (p : Path a (D.c a z)) (hp : ∀ t, p t ∈ D.disc a) :
    A.segment ⟦p⟧ = D.leg (A.vertex a) z := by
  let q := (Path.segment 0 z).map (D.c a).continuous
  let r := q.cast (D.centre a).symm rfl
  have hr (t : I) : r t ∈ D.disc a := by
    refine ⟨(Path.segment 0 z) t,?_,rfl⟩
    apply (convex_ball (0 : D.E) _).segment_subset (mem_ball_self (D.pos a)) hz
    rw [← Path.range_segment]
    exact mem_range_self _
  have e : (⟦p⟧ : Path.Homotopic.Quotient _ _) = ⟦r⟧ :=
    Universal.inside (D.simple a) p r hp hr
  rw [e,start_cast]
  exact congrArg (A.jump (D.ref (A.vertex a)) ≫ ·)
    (chart_edge (A:=A) (D.c a) (Path.segment 0 z)).symm

theorem local_into {a : A.Obj} (p : o ⟶ A.vertex a) {U : Set (Sheet o)}
    (h : IsOpen[D.top o] U) (m : arrive p ∈ U) :
    ∃ W : Set A.Obj, IsOpen W ∧ a ∈ W ∧
      ∀ {b : A.Obj} (q : Path a b), (∀ t, q t ∈ W) → arrive (p ≫ A.segment ⟦q⟧) ∈ U := by
  let V := D.domain (A.vertex a) ∩ D.axis p ⁻¹' U
  have op : IsOpen V := (D.opened.mp h) ⟨_,p⟩
  have z : (0:D.E) ∈ V := ⟨D.zero _,by change D.axis p 0 ∈ U; rwa [D.axis_zero]⟩
  refine ⟨D.c a '' V,D.image_coord a _ inter_subset_left op,⟨0,z,D.centre a⟩,?_⟩
  intro b q hq
  have hb : b ∈ D.c a '' V := q.target ▸ hq 1
  obtain ⟨w,hw,rfl⟩ := hb
  erw [D.local_segment hw.1 q (fun t => image_mono inter_subset_left (hq t))]
  exact hw.2

end Normal

end LeanK6.Divisibility.Uniformization
end

