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

public import LeanK6.Moduli.Stacks.GeneralForms.Detection

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open LeanK6.PeriodMaps.Harmonic.Elliptic
open ClosedHermitianForm (coords)
open Topology Filter Metric Set
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal

namespace LeanK6.Divisibility.GeneralForms

variable {A B D : Orbifold.Atlas}


open scoped unitInterval

variable {w : A.Obj} (R : ∀ x : A.Obj, A.vertex x ⟶ A.vertex w)

def CoherentNear : Prop := ∀ x : A.Obj, ∃ O ∈ 𝓝 x,
  ∀ y : A.Obj, ∀ p : Path x y, (∀ t, p t ∈ O) → A.segment ⟦p⟧ ≫ R y = R x

theorem coherent_interval (h : CoherentNear R) (c : C(I,A.Obj)) :
    A.segment ⟦Path.id.map c.continuous⟧ ≫ R (c 1) = R (c 0) := by
  let : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace
    ⟨0,Set.left_mem_Icc.mpr zero_le_one⟩
  let : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let q (s : I) := PathConnectedSpace.somePath 0 s
  let f (s : I) := A.segment ⟦(q s).map c.continuous⟧ ≫ R (c s)
  have near : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq f).mpr (fun s => ?_)
    obtain ⟨O,ho,local_eq⟩ := h (c s)
    have e := c.continuous.continuousAt.preimage_mem_nhds ho
    filter_upwards [pathComponentIn_mem_nhds e] with t ht
    obtain ⟨p,hp⟩ := (show JoinedIn (c ⁻¹' O) s t from ht)
    have eq : A.segment ⟦(q s).map c.continuous⟧ ≫ A.segment ⟦p.map c.continuous⟧ =
        A.segment ⟦(q t).map c.continuous⟧ := by
      rw [← A.segment_trans]
      apply congrArg A.segment
      have k := (SimplyConnectedSpace.paths_homotopic ((q s).trans p) (q t)).map c
      rw [Path.map_trans] at k
      exact _root_.Quotient.sound k
    change f t = f s
    unfold f
    rw [← eq,Category.assoc,local_eq _ _ hp]
  have h₀ : A.segment ⟦(q 0).map c.continuous⟧ = 𝟙 (A.vertex (c 0)) :=
    (congrArg A.segment (_root_.Quotient.sound
      ((SimplyConnectedSpace.paths_homotopic (q 0) (Path.refl 0)).map c))).trans (A.segment_refl _)
  have h₁ : A.segment ⟦(q 1).map c.continuous⟧ = A.segment ⟦Path.id.map c.continuous⟧ :=
    congrArg A.segment (_root_.Quotient.sound ((SimplyConnectedSpace.paths_homotopic _ _).map c))
  have k := near.apply_eq_of_preconnectedSpace 1 0
  unfold f at k
  rwa [h₀,h₁,Category.id_comp] at k

theorem coherent_path (h : CoherentNear R) {x y : A.Obj} (p : Path x y) :
    A.segment ⟦p⟧ ≫ R y = R x := by
  have endpoints (z u : A.Obj) (e : p 0 = z) (e' : p 1 = u) :
      A.segment ⟦(Path.id.map p.continuous).cast e.symm e'.symm⟧ ≫ R u = R z := by
    subst z u
    exact coherent_interval R h p.toContinuousMap
  exact endpoints x y p.source p.target

theorem orb_thin (h : CoherentNear R)
    (j : ∀ {x y : A.Obj} (g : x ⟶ y), A.jump g ≫ R y = R x) (x y : A.Orb) :
    Subsingleton (x ⟶ y) := by
  have eq {a b : A.Orb} (p : a ⟶ b) : p ≫ R (A.point b) = R (A.point a) := by
    refine A.induction (fun {c d} q => q ≫ R (A.point d) = R (A.point c)) ?_ (@j) ?_ p
    · intro u v q
      obtain ⟨r,rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
      exact coherent_path R h r
    · intro u v z q r hq hr
      erw [Category.assoc,hr,hq]
  exact ⟨fun p q => (cancel_mono (R (A.point y))).mp ((eq p).trans (eq q).symm)⟩

theorem thin_class {X : Type} [Groupoid.{0} X] (h : ∀ x y : X, Subsingleton (x ⟶ y))
    (E : LocalSystem X) (b : E.Z) (x : X) (conn : ∀ y : X, Nonempty (x ⟶ y)) :
    E.classOf b = 0 := by
  apply (E.common_fixed b x conn).mpr
  refine ⟨0,fun p => ?_⟩
  rw [(h x x).elim p (𝟙 x),E.affine_id]


end LeanK6.Divisibility.GeneralForms
end
