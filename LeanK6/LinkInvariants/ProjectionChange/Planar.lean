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

public import LeanK6.LinkInvariants.ProjectionChange.Descent

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.StereoChange
open LinkLimit LinkApprox Framing LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical
variable {I J C E : Type*} {l : Filter I} {k : Filter J} {a b c d x t u r s : ℝ}
    {n m : ℕ} [NeZero n] [NeZero m] {D : Type}


open SphericalLinks Regularization

variable {C : Type} [Finite C] {L : SphereLink C} {F : SphereFraming L}
    {S : Stereo} {h : L.Avoids S} {v w : C → Fin n → E3} {ε : ℝ}

theorem projection_value (q : Projection F S h v w ε) (col : C → D) :
    InChart F S h col (q.diagram col) := by
  have e : Projection.twists (F:=F) (h:=h) = Slabs.countTurns v w := by
    funext i
    rw [Projection.twists,q.projected,q.vectors,(q.compatible i).correction_eq]
    rfl
  unfold InChart Projection.diagram
  rw [e,show (L.project S h).curve = (fun i => curve (v i) ε) from funext q.projected,
    show (F.project S h).vector = (fun i => curve (w i) ε) from funext q.vectors]
  exact rounded_calculates q.toFramedRounding _

theorem canonical_projection (q : Projection F S h v w ε) (col : C → D) :
    q.diagram col = canonical (classOf F col) :=
  Computes.eq ⟨S,h,q.positive,projection_value q col⟩

theorem canonical_planar {col : C → D} {d : FramedLink D} (p : Planar F col d) :
    d = canonical (classOf F col) := by
  let : TopologicalSpace C := ⊥
  obtain ⟨S,h,hs,δ,_,n,inst,v,w,ε,q,k,hk,hp⟩ := p
  let W := projection hs q
  have he : d = W.diagram col := (W.reads col d).mp ⟨k,hk,hp⟩
  rw [he,canonical_projection,motion_class (motion q.toRepresentative)]

theorem planar_iff {col : C → D} {d : FramedLink D} :
    Planar F col d ↔ d = canonical (classOf F col) := by
  refine ⟨canonical_planar,fun h => ?_⟩
  obtain ⟨e,u⟩ := planar_exists F col
  exact (canonical_planar u |>.trans h.symm) ▸ u

theorem canonical_diagram (J : SphericalLinks.Class D) : Diagram J (canonical J) := by
  induction J using class_induction with
  | h F col =>
    obtain ⟨d,p⟩ := planar_exists F col
    simpa only [canonical_planar p] using p.diagram

end LeanK6.Divisibility.StereoChange
end

