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

public import LeanK6.Rigidity.BoundaryForms.Curves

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
open Cochain Moduli Elliptic Topology Filter
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal
open ClosedHermitianForm (coords)
open BoundaryRigidity

variable {m r : ℕ} [NeZero r] (hm : 2 ≤ m) (E : LocalSystem (rootAtlas m r).Orb)
    (ss : E.Semisimple) (c : E.H)

def lifted (p : Labelled m r) : Labelled m r → Labelled m r → E.fiber (rootPoint p.proj) :=
  (stack r hm).form (Point.rho (E.pull (rootModel hm)) (modelPoint p))
    (Point.restrict (E.pull (rootModel hm)) (modelPoint p) (E.pullH (rootModel hm) c))

include ss in
theorem regular (p : Labelled m r) : Tangent.Regular (stack r hm) (lifted hm E c p) :=
  Tangent.regular (stack r hm) _ (Point.split _ (root_model_semisimple hm E ss) (modelPoint p)) _

theorem edge (p q : Labelled m r) :
    ((rootCanonical hm).lift E ss c).val _ _ ((root_paths hm p q).symm 1) = lifted hm E c p q p := by
  rw [root_integral hm E ss c p q,Equiv.apply_symm_apply]
  change lifted hm E c p ((1 : Twisted m r) • q) p = _
  rw [one_smul]

def atLift (p : Labelled m r) :
    Tangent.RealMap (stack r hm).K.E (E.fiber (rootPoint p.proj)) :=
  Tangent.differential (stack r hm) (lifted hm E c p) p

theorem on_curve (γ : C(ℝ,Labelled m r)) (t : ℝ) :
    Atlas.primitive (A := rootAtlas m r) E ((rootCanonical hm).lift E ss c)
      (𝟭 _) (project γ) t = lifted hm E c (γ 0) (γ t) (γ 0) := by
  have e : (rootAtlas m r).segment ⟦Atlas.radial (A := rootAtlas m r) (project γ) t⟧ =
      (root_paths hm (γ 0) (γ t)).symm 1 := by
    apply (root_paths hm (γ 0) (γ t)).injective
    rw [projected_segment,Equiv.apply_symm_apply]
    exact root_segment_one hm ⟦arc γ t⟧
  exact (congrArg (((rootCanonical hm).lift E ss c).val _ _) e).trans (edge hm E ss c _ _)

theorem derivative {γ : C(ℝ,Labelled m r)} {v : (stack r hm).K.E} (h : Line hm γ v) :
    HasValue (Atlas.primitive (A := rootAtlas m r) E ((rootCanonical hm).lift E ss c)
      (𝟭 _) (project γ)) (atLift hm E c (γ 0) v) := by
  obtain ⟨ξ,hξ,h0,he⟩ := h
  refine directional (stack r hm) (regular hm E ss c (γ 0)) (γ 0) hξ h0 ?_
  filter_upwards [he] with t ht
  exact (on_curve hm E ss c γ t).trans (congrArg (fun q => lifted hm E c (γ 0) q (γ 0)) ht)

include ss in
theorem atLift_zero_iff :
    (∀ p v, atLift hm E c p v = 0) ↔ c = 0 := by
  constructor
  · intro h
    obtain ⟨p⟩ := (spheres r).exists_point m hm
    apply (rootResolution hm).injectiveH E
    apply Point.restrict_injective _ (modelPoint p)
    rw [map_zero,map_zero]
    refine Tangent.class_zero_of_differential (s := stack r hm) _
      (Point.split _ (root_model_semisimple hm E ss) (modelPoint p)) _ ?_
    intro q v
    have e := (regular hm E ss c q).map
      ((E.pull (rootModel hm)).T (modelEdge p q 1)) (w' := lifted hm E c p)
      (Point.change_form theory (stack r hm) _ (root_model_semisimple hm E ss)
        (E.pullH (rootModel hm) c) (modelPoint p) (modelPoint q)) q v
    exact e.trans ((congrArg ((E.pull (rootModel hm)).T (modelEdge p q 1)) (h q v)).trans
      (map_zero _))
  · rintro rfl p v
    unfold atLift lifted
    rw [map_zero,map_zero,map_zero,Tangent.differential_zero]

variable {Y : Type} [Groupoid.{0} Y] (L : LocalSystem Y) (tt : L.Semisimple) (a : L.H)
    {b : Representatives Y} {F G : (rootAtlas m r).Orb ⥤ Y}
    (hf : (rootCanonical hm).Admissible b F) (hg : (rootCanonical hm).Admissible b G)

include hf in
theorem derivative_pull {γ : C(ℝ,Labelled m r)} {v : (stack r hm).K.E} (h : Line hm γ v) :
    HasValue (Atlas.primitive (A := rootAtlas m r) L (b.lift L tt a) F (project γ))
      (atLift hm (L.pull F) (L.pullH F a) (γ 0) v) := by
  have d := derivative hm (L.pull F) (hf.semisimple L tt) (L.pullH F a) h
  rw [hf.pull L tt a] at d
  exact d

include hf hg tt in
theorem along (α : F ⟶ G) (p : Labelled m r) (v : (stack r hm).K.E) :
    atLift hm (L.pull G) (L.pullH G a) p v =
      L.parallel (α.app (rootPoint p.proj)) (atLift hm (L.pull F) (L.pullH F a) p v) := by
  obtain ⟨γ,rfl,hγ⟩ := exists_line hm p v
  exact (derivative_pull hm L tt a hg hγ).unique
    (Atlas.derivative α hf hg L tt a (project γ) (derivative_pull hm L tt a hf hγ))


end LeanK6.Divisibility.RootForms
end
