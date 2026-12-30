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

public import LeanK6.Rigidity.Cohomology.Sphere.BoundaryProjective
public import LeanK6.Rigidity.Cohomology.Sphere.Node

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.MonodromyArithmetic
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere
open Geo Geo.SphericalChart ColoredDisk ColoredDisk.FramedLifts LocalSystems.Arithmetic.Curve
open Geo.PointCollisions Geo.Rotate.Node Geo.Latitude Geo.Latitude.Ramification
open Filter Topology
open scoped OnePoint Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 8400
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {α : Type*} (p : List α) (x : LocalSystems.Tests p)

namespace NodeFamily
def parameter (t : ℂ) : ℂ := Arc.scale.a.val * t

theorem transverse : HasDerivAt parameter Arc.scale.a.val 0 ∧ Arc.scale.a.val ≠ 0 :=
  ⟨by simpa [parameter] using! (hasDerivAt_id' (0 : ℂ)).const_mul Arc.scale.a.val,
    Arc.scale.a.property.2.2⟩

theorem parameter_zero : parameter 0 = 0 := mul_zero _

theorem parameter_ne {t : ℂ} (ht : t ≠ 0) : parameter t ≠ 0 :=
  mul_ne_zero transverse.2 ht

def moving (i : Fin p.length) :=
  PointCollisions.inside (leftEnd p x) (width p x) ((route p x).labels i)

def child : Finset (Fin p.length) := Finset.univ.filter (moving p x)

theorem mem_child (i : Fin p.length) :
    i ∈ child p x ↔ leftEnd p x ≤ ((route p x).labels i).val ∧
      ((route p x).labels i).val < leftEnd p x + width p x := by
  simp [child,moving,PointCollisions.inside]

theorem card_child : (child p x).card = width p x := by
  rw [← Finset.card_range (width p x)]
  refine Finset.card_bij (fun i _ => ((route p x).labels i).val - leftEnd p x) ?_ ?_ ?_
  · intro i hi
    rw [mem_child] at hi
    exact Finset.mem_range.mpr (by omega)
  · intro i hi j hj e
    rw [mem_child] at hi hj
    apply (route p x).labels.injective
    apply Fin.ext
    omega
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    have b : leftEnd p x + width p x ≤ p.length := x.2.property
    let a : Fin p.length := ⟨leftEnd p x + k,by omega⟩
    refine ⟨(route p x).labels.symm a,?_,?_⟩
    · rw [mem_child,Equiv.apply_symm_apply]
      exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hk' _⟩
    · rw [Equiv.apply_symm_apply]
      exact Nat.add_sub_cancel_left _ _

theorem stable_labels (ha : 2 ≤ width p x) (hb : width p x + 2 ≤ p.length) :
    2 ≤ (child p x).card ∧ 2 ≤ (child p x)ᶜ.card := by
  rw [Finset.card_compl,Fintype.card_fin,card_child]
  exact ⟨ha,by omega⟩

def base (i : Fin p.length) := center (leftEnd p x) (width p x) ((route p x).labels i)

def place (t : ℂ) (i : Fin p.length) :=
  arc p.length (leftEnd p x) (width p x) (parameter t) ((route p x).labels i)

theorem inner {i : Fin p.length} (hi : moving p x i) (t : ℂ) :
    place p x t i = (((route p x).labels i).val : ℂ) * parameter t :=
  arc_inner hi _

theorem outer {i : Fin p.length} (hi : ¬moving p x i) (t : ℂ) :
    place p x t i = base p x i := by
  unfold moving at hi
  rw [place,arc,speed,ite_eq_right hi,zero_mul,add_zero]; rfl

theorem base_ne {i : Fin p.length} (hi : ¬moving p x i) : base p x i ≠ 0 := by
  let a := (route p x).labels i
  have small : (a.val : ℝ) < p.length := Nat.cast_lt.mpr a.isLt
  have nn := Nat.cast_nonneg (α := ℝ) a.val
  change ¬(leftEnd p x ≤ a.val ∧ a.val < leftEnd p x + width p x) at hi
  change center (leftEnd p x) (width p x) a ≠ 0
  unfold center
  intro h
  split_ifs at h
  · have e := congrArg Complex.re h
    simp at e
    linarith
  · omega
  · have e := congrArg Complex.re h
    simp at e
    linarith

theorem place_eq (t : Arc.Rim) :
    (curve p x 1 t).1.val = place p x t.val := by
  rw [(node_rational_coordinates p x 1 t).1,pow_one]
  rfl

theorem injective (t : Arc.Rim) : Function.Injective (place p x t.val) := by
  rw [← place_eq p x t]
  exact (curve p x 1 t).1.property

/-- The graph x = δ y in two projective lines. Near the node the
coordinates (u,v) = (x,1/y) satisfy u v = δ. -/
def family (t : ℂ) := Rotate.Node.fiber 0 (parameter t)

theorem family_node (t : ℂ) :
    nodeChart 0 ⁻¹' family t = {q : ℂ × ℂ | q.1 * q.2 = parameter t} :=
  nodeChart_preimage _ _

theorem central :
    family 0 = ({↑(0 : ℂ)} : Set Line) ×ˢ Set.univ ∪ Set.univ ×ˢ ({∞} : Set Line) ∧
    (({↑(0 : ℂ)} : Set Line) ×ˢ (Set.univ : Set Line)) ∩
      (Set.univ ×ˢ ({∞} : Set Line)) = {((↑(0 : ℂ), ∞) : Line × Line)} := by
  rw [family,parameter_zero]
  exact central_components 0

def smooth (t : ℂ) (ht : t ≠ 0) : Line ≃ₜ family t :=
  Rotate.Node.smoothFiber _ _ (parameter_ne ht)

def sectionPoint (t : ℂ) (i : Fin p.length) : Line × Line :=
  (↑(place p x t i), if moving p x i then ↑(((route p x).labels i).val : ℂ)
    else reciprocal (parameter t / base p x i))

theorem place_analytic (t : ℂ) (i : Fin p.length) : AnalyticAt ℂ (fun z => place p x z i) t := by
  unfold place arc parameter
  exact analyticAt_const.fun_add (analyticAt_const.fun_mul (analyticAt_const.fun_mul analyticAt_id))

theorem continuous_section (i : Fin p.length) : Continuous (fun t => sectionPoint p x t i) := by
  have a := OnePoint.continuous_coe.comp
    (continuous_iff_continuousAt.mpr (fun t => (place_analytic p x t i).continuousAt))
  by_cases hi : moving p x i
  · simp only [sectionPoint,ite_eq_left hi]
    exact a.prodMk continuous_const
  · simp only [sectionPoint,ite_eq_right hi]
    apply a.prodMk
    exact reciprocal_continuous.comp (by unfold parameter; fun_prop)

theorem section_mem (t : ℂ) (i : Fin p.length) : sectionPoint p x t i ∈ family t := by
  by_cases hi : moving p x i
  · rw [sectionPoint,ite_eq_left hi,family,mem_finite,inner p x hi,zero_add,mul_comm]
  · rw [sectionPoint,ite_eq_right hi,outer p x hi]
    have e := (mem_node_chart 0 (parameter t) (base p x i) (parameter t / base p x i)).mpr
      (mul_div_cancel₀ _ (base_ne p x hi))
    simpa only [zero_add,family] using! e

theorem avoids (t : ℂ) (i : Fin p.length) :
    sectionPoint p x t i ≠ (↑(0:ℂ), (∞ : Line)) := by
  by_cases hi : moving p x i
  · rw [sectionPoint,ite_eq_left hi]
    exact fun e => OnePoint.coe_ne_infty _ (congrArg Prod.snd e)
  · rw [sectionPoint,outer p x hi]
    exact fun e => base_ne p x hi (OnePoint.coe_eq_coe.mp (congrArg Prod.fst e))

theorem central_inner {i : Fin p.length} (hi : moving p x i) :
    sectionPoint p x 0 i =
      (↑(0 : ℂ),↑(((route p x).labels i).val : ℂ)) := by
  rw [sectionPoint,ite_eq_left hi,inner p x hi,parameter_zero,mul_zero]

theorem central_outer {i : Fin p.length} (hi : ¬moving p x i) :
    sectionPoint p x 0 i = (↑(base p x i),∞) := by
  rw [sectionPoint,ite_eq_right hi,outer p x hi,parameter_zero,zero_div,reciprocal_zero]

theorem section_injective (t : ℂ) (ht : ‖t‖ ≤ 1) :
    Function.Injective (sectionPoint p x t) := by
  intro i j e
  by_cases h : t = 0
  · subst t
    by_cases hi : moving p x i <;> by_cases hj : moving p x j
    · rw [central_inner p x hi, central_inner p x hj] at e
      have hc := OnePoint.coe_eq_coe.mp (congrArg Prod.snd e)
      apply (route p x).labels.injective
      exact Fin.ext (Nat.cast_injective (R := ℂ) hc)
    · rw [central_inner p x hi, central_outer p x hj] at e
      exact False.elim (OnePoint.coe_ne_infty _ (congrArg Prod.snd e))
    · rw [central_outer p x hi, central_inner p x hj] at e
      exact False.elim (OnePoint.infty_ne_coe _ (congrArg Prod.snd e))
    · rw [central_outer p x hi, central_outer p x hj] at e
      apply injective p x Arc.unit
      rw [outer p x hi,outer p x hj]
      exact OnePoint.coe_eq_coe.mp (congrArg Prod.fst e)
  · exact injective p x ⟨t,h,ht⟩ (OnePoint.coe_eq_coe.mp (congrArg Prod.fst e))

/-- The tangent in the coordinate on the component carrying the mark. -/
def vector (i : Fin p.length) : ℂ := if moving p x i then 1 else Complex.I

theorem nonzero (i : Fin p.length) : vector p x i ≠ 0 := by
  unfold vector
  split
  · exact one_ne_zero
  · exact Complex.I_ne_zero

/-- Inverse change of coordinates from the affine line to that component. -/
def localCoord (t : ℂ) (i : Fin p.length) (z : ℂ) : ℂ :=
  if moving p x i then z / parameter t else z

def specialCoord (i : Fin p.length) : ℂ :=
  if moving p x i then (((route p x).labels i).val : ℂ) else base p x i

theorem read (t : ℂ) (ht : t ≠ 0) (i : Fin p.length) :
    localCoord p x t i (place p x t i) = specialCoord p x i := by
  by_cases h : moving p x i
  · rw [localCoord,ite_eq_left h,specialCoord,ite_eq_left h,inner p x h,
      mul_div_cancel_right₀ _ (parameter_ne ht)]
  · rw [localCoord,ite_eq_right h,specialCoord,ite_eq_right h,outer p x h]

def tv (i : Fin p.length) : ℂ → ℂ :=
  fun t => if moving p x i then vector p x i * parameter t else vector p x i

theorem component_vector (t : Arc.Rim) (i : Fin p.length) :
    HasDerivAt (fun u : ℂ => localCoord p x t.val i
      (place p x t.val i + u * ((curve p x 1 t).2 i).val)) (vector p x i) 0 := by
  have h := nodeArc_trivial_component_frames p x 1 t i
  dsimp only at h
  rw [place_eq p x t,pow_one] at h
  by_cases hc : PointCollisions.inside (leftEnd p x) (width p x) ((route p x).labels i)
  · simpa only [localCoord,vector,moving,parameter,ite_eq_left hc] using! h
  · simpa only [localCoord,vector,moving,parameter,ite_eq_right hc] using! h

/-- Inverting the differential recovers the affine frame. Since we use
the frame in the component coordinate, no residual turn is introduced. -/
theorem recover {i : Fin p.length} {t w : ℂ} (ht : t ≠ 0)
    (h : HasDerivAt (fun u : ℂ => localCoord p x t i (place p x t i + u * w))
      (vector p x i) 0) : w = tv p x i t := by
  have hw : HasDerivAt (fun u : ℂ => place p x t i + u * w) w 0 := by
    simpa only [one_mul] using! (((hasDerivAt_id' (0 : ℂ)).mul_const w).const_add (place p x t i))
  by_cases hm : moving p x i
  · simp only [localCoord,ite_eq_left hm] at h
    simp only [tv,ite_eq_left hm]
    exact (div_eq_iff (parameter_ne ht)).mp ((hw.div_const _).unique h)
  · simp only [localCoord,ite_eq_right hm] at h
    exact (hw.unique h).trans (by simp [tv,hm])

/-- A one-node smoothing with stable marked central fiber and nonzero frames in the
component charts. All identifications are on the ordered test arc with the chosen
labelling, including the polar chart. -/
structure Smoothing : Prop where
  stable : 2 ≤ (child p x).card ∧ 2 ≤ (child p x)ᶜ.card
  simple : HasDerivAt parameter Arc.scale.a.val 0 ∧ Arc.scale.a.val ≠ 0
  node : ∀ t, nodeChart 0 ⁻¹' family t = {q : ℂ × ℂ | q.1 * q.2 = parameter t}
  singular : family 0 = ({↑(0 : ℂ)} : Set Line) ×ˢ Set.univ ∪ Set.univ ×ˢ ({∞} : Set Line) ∧
    (({↑(0 : ℂ)} : Set Line) ×ˢ (Set.univ : Set Line)) ∩
      (Set.univ ×ˢ ({∞} : Set Line)) = {((↑(0 : ℂ), ∞) : Line × Line)}
  generic : ∀ t, t ≠ 0 → Nonempty (Line ≃ₜ family t)
  marks : ∀ i, Continuous (fun t => sectionPoint p x t i)
  onFiber : ∀ t i, sectionPoint p x t i ∈ family t ∧
    sectionPoint p x t i ≠ (↑(0:ℂ), (∞ : Line))
  labels : ∀ t : ℂ, ‖t‖ ≤ 1 → Function.Injective (sectionPoint p x t)
  inside : ∀ i, moving p x i → sectionPoint p x 0 i =
    (↑(0 : ℂ),↑(((route p x).labels i).val : ℂ))
  outside : ∀ i, ¬moving p x i → sectionPoint p x 0 i = (↑(base p x i),∞)
  localMark : ∀ t, t ≠ 0 → ∀ i, localCoord p x t i (place p x t i) = specialCoord p x i
  affine : ∀ t : Arc.Rim, (curve p x 1 t).1.val = place p x t.val
  nonvanishing : ∀ i, vector p x i ≠ 0
  tangents : ∀ (t : Arc.Rim) i, HasDerivAt (fun u : ℂ => localCoord p x t.val i
    (place p x t.val i + u * ((curve p x 1 t).2 i).val)) (vector p x i) 0

theorem one_node (ha : 2 ≤ width p x) (hb : width p x + 2 ≤ p.length) :
    Smoothing p x :=
  ⟨stable_labels p x ha hb,transverse,family_node,central,fun t h => ⟨smooth t h⟩,
    continuous_section p x,fun t i => ⟨section_mem p x t i,avoids p x t i⟩,
    section_injective p x,fun _ h => central_inner p x h,fun _ h => central_outer p x h,
    read p x,place_eq p x,
    nonzero p x,component_vector p x⟩

end NodeFamily

end LeanK6.Divisibility.MonodromyArithmetic
end
