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

public import LeanK6.Rigidity.Cohomology.Charts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
A trivialization of the atlas gives a presheaf map from the constant
presheaf to the sheaf of flat sections. A flat section near any point
is the image of its value in this trivialization.
-/

noncomputable section

open CategoryTheory TopologicalSpace Filter Topology Opposite

namespace LeanK6.PeriodMaps.Sphere.Geo.Derived

open SNC

universe u v

set_option maxHeartbeats 590000
set_option synthInstance.maxHeartbeats 76000
set_option synthInstance.maxSize 1800
set_option maxRecDepth 5000

variable {X V : Type u} [TopologicalSpace X] [AddCommGroup V] [Module ℂ V] {I : Type v}
  (D : Atlas.Charts X (V ≃ₗ[ℂ] V) I) (i : I) (cover : ∀ x, x ∈ D.U i)

include cover in
theorem flat_frame (U : Opens X) (v : V) :
    LocalSystems.Edge.Flat D U (fun x => (D.g i x).symm v) := by
  intro j x _ hx
  filter_upwards [D.trans j i x hx (cover x)] with y e
  exact DFunLike.congr_fun e v

def frameSection (cover : ∀ x, x ∈ D.U i) (U : Opens X) :
    V →+ ↥(SNC.sections D (U : Set X)) where
  toFun v := ⟨fun x => (D.g i x.val).symm v, _, flat_frame D i cover U v, fun _ => rfl⟩
  map_zero' := by
    apply Subtype.ext
    funext x
    exact map_zero (D.g i x.val).symm
  map_add' v w := by
    apply Subtype.ext
    funext x
    exact map_add (D.g i x.val).symm v w

def frameMap (cover : ∀ x, x ∈ D.U i) :
    (Functor.const (Opens X)ᵒᵖ).obj (AddCommGrpCat.of V) ⟶ (localSystem D).obj where
  app U := AddCommGrpCat.ofHom (frameSection D i cover U.unop)
  naturality _ _ _ := rfl

include cover in
theorem frame_injective (U : Opens X) (x : X) (hx : x ∈ U) :
    Function.Injective ((frameMap D i cover).app (op U)) := by
  intro a b e
  exact (D.g i x).symm.injective (congrArg
    (fun s : SNC.sections D (U : Set X) => s.val ⟨x, hx⟩) e)

include cover in
theorem frame_local (U : Opens X) (s : Sec (localSystem D) U) (x : X) (hx : x ∈ U) :
    ∃ W : Opens X, x ∈ W ∧ ∃ h : W ≤ U, ∃ v : V,
      (frameMap D i cover).app (op W) v = res (localSystem D) h s := by
  let t : SNC.sections D (U : Set X) := s
  obtain ⟨a, flat, e⟩ := t.property
  obtain ⟨W, sub, opW, hxW⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (U.isOpen.mem_nhds hx) (flat i x hx (cover x)))
  have h : (⟨W, opW⟩ : Opens X) ≤ U := fun _ hz => (sub hz).1
  refine ⟨⟨W, opW⟩, hxW, h, D.g i x (a x), ?_⟩
  apply Subtype.ext
  funext z
  change (D.g i z.val).symm (D.g i x (a x)) = t.val ⟨z.val, h z.property⟩
  rw [e, LinearEquiv.symm_apply_eq]
  exact (sub z.property).2.symm

end LeanK6.PeriodMaps.Sphere.Geo.Derived
