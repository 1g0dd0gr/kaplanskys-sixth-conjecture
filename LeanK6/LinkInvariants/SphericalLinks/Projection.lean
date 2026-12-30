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

public import LeanK6.LinkInvariants.SphericalLinks.Classes

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.SphericalLinks

open LeanK6.Statements LeanK6.Statements.Links
open LinkApprox Regularization Spatial Braiding SpatialBraid
open Set Filter Topology

variable {A C : Type} [Finite C] {L : SphereLink C} (F : SphereFraming L) (color : C → A)
    {S : Stereo} {h : L.Avoids S} {δ : ℝ} {n : ℕ} [NeZero n]
    {v w : C → Fin n → E3} {ε : ℝ}

structure Projection (F : SphereFraming L) (S : Stereo) (h : L.Avoids S)
    (v w : C → Fin n → E3) (ε : ℝ) : Prop extends FramedRounding v w ε where
  positive : S.Positive
  projected : ∀ i, (L.project S h).curve i = curve (v i) ε
  vectors : ∀ i, (F.project S h).vector i = curve (w i) ε
  ordered : OrderedSweep v ε polygon.events

variable {F color}

theorem projection [TopologicalSpace C] (hs : S.Positive) (q : NondegenerateHeight F S h δ v w ε) :
    Projection q.frame S q.avoids v w ε :=
  ⟨q.toFramedRounding,hs,q.toRepresentative.project_curve,q.toRepresentative.project_field,q.ordered⟩

namespace Projection
variable (q : Projection F S h v w ε) (color : C → A)

def twists (i : C) : ℤ :=
  Framing.correction (deriv ((L.project S h).curve i)) ((F.project S h).vector i)

include q in
theorem correction (k : C → ℤ) :
    SmoothCorrection v w ε k ↔ twists (F:=F) (h:=h) = k := by
  constructor
  · intro hk
    funext i
    rw [twists,q.projected,q.vectors,(q.compatible i).correction_eq]
    exact ((q.compatible i).twist _).mp (hk i)
  · intro e i
    apply ((q.compatible i).twist _).mpr
    rw [← (q.compatible i).correction_eq,← e,twists,q.projected,q.vectors]

def diagram : FramedLink A :=
  q.polygon.link color (twists (F:=F) (h:=h))

theorem reads (D : FramedLink A) :
    (∃ k, SmoothCorrection v w ε k ∧ Presents q.polygon color k D) ↔ D = q.diagram color := by
  constructor
  · rintro ⟨k,hk,hd⟩
    rw [← (q.correction _).mp hk] at hd
    exact hd.eq
  · rintro rfl
    exact ⟨_,(q.correction _).mpr rfl,q.polygon.presents _ _⟩

end Projection

inductive Diagram : Class A → FramedLink A → Prop where
  | planar {C : Type} [Finite C] {L : SphereLink C} {F : SphereFraming L}
      {S : Stereo} {h : L.Avoids S} {n : ℕ} [NeZero n] {v w : C → Fin n → E3} {ε : ℝ}
      (q : Projection F S h v w ε) (color : C → A) :
      Diagram (classOf F color) (q.diagram color)
  | annular {S : Stereo} {p : List A} {u : Script p p} {D : FramedLink A} :
      Realizes S u D → Diagram (classOf (framing S u) (paint u)) D

theorem Planar.diagram {D : FramedLink A} (r : Planar F color D) : Diagram (classOf F color) D := by
  let : TopologicalSpace C := ⊥
  obtain ⟨S,h,hs,δ,_,n,inst,v,w,ε,q,k,hk,hp⟩ := r
  let W := projection hs q
  have he : D = W.diagram color := (W.reads color D).mp ⟨k,hk,hp⟩
  rw [he,motion_class (motion q.toRepresentative)]
  exact Diagram.planar W color

theorem Displays.diagram {D : FramedLink A} (r : Displays F color D) : Diagram (classOf F color) D := by
  cases r with
  | planar h => exact h.diagram
  | annular h => exact .annular h

theorem Represents.diagram {J : Class A} {D : FramedLink A} (h : Represents J D) : Diagram J D := by
  obtain ⟨_,rfl,r⟩ := h
  exact r.diagram

theorem all_classes (J : Class A) : ∃ D, Diagram J D := by
  obtain ⟨D,h⟩ := represents J
  exact ⟨D,h.diagram⟩

theorem all_diagrams (D : FramedLink A) : ∃ J, Diagram J D := by
  obtain ⟨J,h⟩ := realized D
  exact ⟨J,h.diagram⟩

theorem Diagram.empty {J : Class A} {D : FramedLink A} (r : Diagram J D) (h : count J = 0) :
    D = FramedLink.none A := by
  cases r with
  | planar q c =>
    rw [count_class] at h
    have empty {B : Type} [Finite B] (e : Nat.card B = 0) : IsEmpty B := by
      by_contra! ne
      exact Nat.card_pos.ne' e
    have := empty h
    exact q.polygon.link_empty _ _
  | annular r => exact (representative _ _ (.annular r)).empty h

end LeanK6.Divisibility.SphericalLinks
end

