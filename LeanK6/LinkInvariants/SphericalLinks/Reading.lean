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

public import LeanK6.LinkInvariants.Regularization.NondegenerateHeight
public import LeanK6.LinkInvariants.Embeddings.Sphere
public import LeanK6.LinkInvariants.ClosedBraids.BraidClosure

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

def Planar (D : FramedLink A) : Prop :=
  letI : TopologicalSpace C := ⊥
  ∃ (S : Stereo) (h : L.Avoids S), S.Positive ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ n : ℕ, ∃ _ : NeZero n, ∃ (v w : C → Fin n → E3) (ε : ℝ)
      (q : NondegenerateHeight F S h δ v w ε) (k : C → ℤ),
      SmoothCorrection v w ε k ∧ Presents q.polygon color k D

theorem planar_exists : ∃ D : FramedLink A, Planar F color D := by
  let : TopologicalSpace C := ⊥
  have : DiscreteTopology C := ⟨rfl⟩
  obtain ⟨S,h,hs,δ,hδ,n,_,inst,v,w,_,_,ε,_,q⟩ := sphere_morse F 3 1 one_pos
  obtain ⟨D,⟨k,hk,hd⟩,_⟩ := q.toRepresentative.presentation color
  exact ⟨D,S,h,hs,δ,hδ,n,inst,v,w,ε,q,k,hk,hd⟩

inductive Displays {A : Type} : ∀ {C : Type} [Finite C] {L : SphereLink C},
    SphereFraming L → (C → A) → FramedLink A → Prop where
  | planar {C : Type} [Finite C] {L : SphereLink C} {F : SphereFraming L} {color : C → A}
      {D : FramedLink A} : Planar F color D → Displays F color D
  | annular {S : Stereo} {p : List A} {u : Script p p} {D : FramedLink A} :
      Realizes S u D → Displays (framing S u) (paint u) D

theorem diagram_exists : ∃ D : FramedLink A, Displays F color D :=
  (planar_exists F color).imp fun _ h => .planar h

theorem spatial_exists (D : FramedLink A) :
    ∃ (C : Type) (_ : Finite C) (L : SphereLink C) (F : SphereFraming L) (color : C → A),
      Displays F color D := by
  obtain ⟨S,p,u,_,_,h⟩ := braid_closure_spatial D
  exact ⟨Pieces u,inferInstance,geometric S u,framing S u,paint u,.annular h⟩

variable {F color} {D : FramedLink A}

theorem Planar.empty [IsEmpty C] (h : Planar F color D) : D = FramedLink.none A := by
  obtain ⟨S,h,_,δ,_,n,inst,v,w,ε,q,k,_,hp⟩ := h
  exact hp.empty

theorem Planar.braid (h : Planar F color D) :
    ∃ (S : Stereo) (p : List A) (u : Script p p),
      Realizes S u D ∧ Displays (framing S u) (paint u) D ∧ D = Closure.close u.draw := by
  obtain ⟨S,_,hs,_⟩ := h
  obtain ⟨p,u,_,he,hr⟩ := link_in_chart S hs D
  exact ⟨S,p,u,hr,.annular hr,he⟩

end LeanK6.Divisibility.SphericalLinks
end

