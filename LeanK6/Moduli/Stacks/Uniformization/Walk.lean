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

public import LeanK6.Moduli.Stacks.Uniformization.Inside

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

theorem walk (c : C(I,A.Obj)) (p : o ⟶ A.vertex (c 0)) :
    letI := D.top o
    Joined (arrive p) (arrive (p ≫ A.segment ⟦Path.id.map c.continuous⟧)) := by
  let _ := D.top o
  let : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace
    ⟨0,Set.left_mem_Icc.mpr zero_le_one⟩
  let : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let start (s : I) := PathConnectedSpace.somePath 0 s
  let route (s : I) := p ≫ A.segment ⟦(start s).map c.continuous⟧
  let f (s : I) : Sheet o := arrive (route s)
  have fc : Continuous f := by
    refine continuous_def.mpr fun U h => isOpen_iff_mem_nhds.mpr fun s hs => ?_
    obtain ⟨W,hw,m,k⟩ := D.local_into (route s) h hs
    have e := c.continuous.continuousAt.preimage_mem_nhds (hw.mem_nhds m)
    filter_upwards [pathComponentIn_mem_nhds e] with t ht
    obtain ⟨q,hq⟩ := (show JoinedIn (c ⁻¹' W) s t from ht)
    have a : (⟦(start t).map c.continuous⟧ : Path.Homotopic.Quotient _ _) =
        ⟦((start s).trans q).map c.continuous⟧ :=
      _root_.Quotient.sound ((SimplyConnectedSpace.paths_homotopic _ _).map c)
    change arrive (p ≫ A.segment ⟦(start t).map c.continuous⟧) ∈ U
    rw [a,Path.map_trans]
    erw [A.segment_trans (⟦(start s).map c.continuous⟧) (⟦q.map c.continuous⟧),← Category.assoc]
    exact k (q.map c.continuous) hq
  refine ⟨⟨⟨f,fc⟩,?_,?_⟩⟩
  · have h : (⟦(start 0).map c.continuous⟧ : Path.Homotopic.Quotient _ _) = Path.Homotopic.Quotient.refl (c 0) :=
      _root_.Quotient.sound ((SimplyConnectedSpace.paths_homotopic (start 0) (Path.refl 0)).map c)
    change arrive (p ≫ A.segment ⟦(start 0).map c.continuous⟧) = _
    rw [h,A.segment_refl,Category.comp_id]
  · have h : (⟦(start 1).map c.continuous⟧ : Path.Homotopic.Quotient _ _) =
        ⟦Path.id.map c.continuous⟧ :=
      _root_.Quotient.sound ((SimplyConnectedSpace.paths_homotopic _ _).map c)
    change arrive (p ≫ A.segment ⟦(start 1).map c.continuous⟧) = _
    rw [h]

theorem step {a b : A.Obj} (q : Path a b) (p : o ⟶ A.vertex a) :
    letI := D.top o
    Joined (arrive p) (arrive (p ≫ A.segment ⟦q⟧)) := by
  let _ := D.top o
  have endpoints (x y : A.Obj) (e : q 0 = x) (e' : q 1 = y) (r : o ⟶ A.vertex x) :
      Joined (arrive r) (arrive (r ≫ A.segment ⟦(Path.id.map q.continuous).cast e.symm e'.symm⟧)) := by
    subst x y
    exact D.walk q.toContinuousMap r
  exact endpoints a b q.source q.target p

theorem extend (q : x ⟶ y) (p : o ⟶ x) :
    letI := D.top o
    Joined (arrive p) (arrive (p ≫ q)) := by
  let _ := D.top o
  refine A.induction (fun {a _} f => ∀ r : o ⟶ a, Joined (arrive r) (arrive (r ≫ f))) ?_ ?_ ?_ q p
  · intro a b γ r
    obtain ⟨w,rfl⟩ := _root_.Quotient.exists_rep γ
    exact D.step w r
  · intro a b f r
    rw [add_jump r (A.jump f) ⟨f,rfl⟩]
  · intro a b c f g hf hg r
    rw [← Category.assoc]
    exact (hf r).trans (hg (r ≫ f))

theorem connected (o : A.Orb) : letI := D.top o; PathConnectedSpace (Sheet o) := by
  let _ := D.top o
  refine (pathConnectedSpace_iff _).mpr ⟨inferInstance,?_⟩
  intro u v
  obtain ⟨⟨x,p⟩,rfl⟩ := arrive_surjective u
  obtain ⟨⟨y,q⟩,rfl⟩ := arrive_surjective v
  have h := D.extend (inv p ≫ q) p
  rw [IsIso.hom_inv_id_assoc] at h
  exact h

end Normal

end LeanK6.Divisibility.Uniformization
end

