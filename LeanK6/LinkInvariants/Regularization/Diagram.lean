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

public import LeanK6.LinkInvariants.Regularization.Transversality

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Regularization
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing
open LeanK6.Divisibility.Spatial LeanK6.Divisibility.LinkPosition Set Function Filter Topology

def planeMap : E3 →L[ℝ] (Fin 2 → ℝ) :=
  { toFun := plane
    map_add' := plane_add
    map_smul' := plane_smul
    cont := continuous_plane }

variable {C : Type*} {n : ℕ} [NeZero n] {v : C → Fin n → E3}
  {ε s t : ℝ} {i j : C} {a b : Vertex C n}

def imageCurve (v : C → Fin n → E3) (ε : ℝ) (i : C) : ℝ → Fin 2 → ℝ :=
  plane ∘ curve (v i) ε

def atEdge (a : Vertex C n) (s : ℝ) : ℝ := (a.2.val + s) / n

theorem polygon_atEdge (v : C → Fin n → E3) (a : Vertex C n) (hs : s ∈ Ioo (0 : ℝ) 1) :
    polygonFin (v a.1) (atEdge a s) = point v a s :=
  polygonFin_edge (v a.1) a.2 (Ioo_subset_Icc_self hs)

theorem crossing_atEdge (hab : a ≠ b) (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hx : point v a s 0 = point v b t 0) (hy : point v a s 1 = point v b t 1) :
    Crossing (fun i => polygonFin (v i)) a.1 b.1 (atEdge a s) (atEdge b t) := by
  constructor
  · rintro ⟨he,k,hk⟩
    have h := edge_parameter_unique (k := a.2) (l := b.2)
      (Ioo_subset_Ico_self hs) (Ioo_subset_Ico_self ht) (m := k) hk
    exact hab (Prod.ext he h.1)
  · dsimp only
    rw [polygon_atEdge v a hs, polygon_atEdge v b ht]
    funext r
    fin_cases r
    · exact hx
    · exact hy

namespace Rounding

variable (h : Rounding v ε)

include h

theorem image_smooth (i : C) : ContDiff ℝ 1 (imageCurve v ε i) :=
  planeMap.contDiff.comp (curve_smooth (v i) h.width)

theorem image_deriv (i : C) (s : ℝ) :
    deriv (imageCurve v ε i) s = plane (deriv (curve (v i) ε) s) :=
  (planeMap.hasFDerivAt.comp_hasDerivAt s
    (((curve_smooth (v i) h.width).differentiable one_ne_zero) s).hasDerivAt).deriv

theorem image_immersed (i : C) (s : ℝ) : deriv (imageCurve v ε i) s ≠ 0 := by
  rw [h.image_deriv]
  exact plane_ne_zero ((h.regular i).nonvertical s)

theorem image_transverse (hc : Crossing (fun i => curve (v i) ε) i j s t) :
    LinearIndependent ℝ ![deriv (imageCurve v ε i) s, deriv (imageCurve v ε j) t] := by
  rw [h.image_deriv, h.image_deriv]
  exact h.projected_independent hc

theorem branches (hc : Crossing (fun i => curve (v i) ε) i j s t) :
    curve (v i) ε s 2 = edgeAt (cycle C n) (zCoord v) (yCoord v)
      (branch n i s) (curve (v i) ε s 1) := by
  have ha := (h.height hc).z h.polygon
  rw [h.position hc] at ha
  exact ha

variable [Finite C] {es : List (Event (Vertex C n))}

theorem crossing_event (T : Sweep h.polygon es) (hc : Crossing (fun i => curve (v i) ε) i j s t) :
    ∃! e, e ∈ es ∧ e.height = curve (v i) ε s 1 ∧
      ∃ a b over, e.move = .cross a b over ∧ EdgeEq (branch n i s) (branch n j t) a b ∧
        edgeSlope (cycle C n) (xCoord v) (yCoord v) b < edgeSlope (cycle C n) (xCoord v) (yCoord v) a ∧
        (over = true ↔ edgeAt (cycle C n) (zCoord v) (yCoord v) b e.height <
          edgeAt (cycle C n) (zCoord v) (yCoord v) a e.height) := by
  obtain ⟨e,⟨he,hh,a,b,over,hm,hb,hl,hz⟩,_⟩ :=
    T.trace.crossing h.polygon.regular h.polygon.short (h.hit hc)
  refine ⟨e, ⟨he,hh,a,b,over,hm,hb,hl,by rwa [hh]⟩, ?_⟩
  exact fun _ h' => T.trace.eq_of_height_eq h'.1 he (h'.2.1.trans hh.symm)

theorem event_crossing (T : Sweep h.polygon es) {e : Event (Vertex C n)} {over : Bool}
    (he : e ∈ es) (hm : e.move = .cross a b over) :
    ∃ s t, AtHeight v a e.height s ∧ AtHeight v b e.height t ∧
      Crossing (fun i => curve (v i) ε) a.1 b.1 (atEdge a s) (atEdge b t) ∧
      curve (v a.1) ε (atEdge a s) = point v a s ∧ curve (v b.1) ε (atEdge b t) = point v b t ∧
      if over then curve (v b.1) ε (atEdge b t) 2 < curve (v a.1) ε (atEdge a s) 2
        else curve (v a.1) ε (atEdge a s) 2 < curve (v b.1) ε (atEdge b t) 2 := by
  have hh : Hit (cycle C n) (xCoord v) (yCoord v) a b e.height := by
    have ha := (T.trace.sound e he).action
    rw [hm] at ha
    cases ha with
    | cross _ _ _ H => exact H
  obtain ⟨hab,s,t,hs,ht,hx⟩ := h.polygon.hit_iff.mp hh
  have hc := crossing_atEdge hab hs.1 ht.1 hx (hs.2.trans ht.2.symm)
  obtain ⟨h₁,h₂⟩ := h.straight hc
  have ha := h₁.eq_of_nhds.trans (polygon_atEdge v a hs.1)
  have hb := h₂.eq_of_nhds.trans (polygon_atEdge v b ht.1)
  refine ⟨s,t,hs,ht,h.crossing_iff.mpr hc,ha,hb,?_⟩
  rw [ha,hb]
  exact (T.cross he hm hs ht).2

end Rounding

end LeanK6.Divisibility.Regularization
