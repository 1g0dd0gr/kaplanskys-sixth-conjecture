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

public import LeanK6.LinkInvariants.ProjectionChange.Motion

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


open SphericalLinks

variable {B C : Type} [Finite C] [Finite B] {L M : SphereLink C} {F : SphereFraming L}
    {G : SphereFraming M} {col : C → D} {d e : FramedLink D}

theorem same_data (p : ∀ i t, L.curve i t = M.curve i t)
    (q : ∀ i t, F.vector i t = G.vector i t) :
    Computes F col d → Computes G col d := by
  rintro ⟨S,h,s,m⟩
  have u : M.Avoids S := fun i t => by rw [← p]; exact h i t
  have v : (L.project S h).curve = (M.project S u).curve := by
    funext i t
    simp only [SphereLink.project_curve,p]
  have w : (F.project S h).vector = (G.project S u).vector := by
    funext i t
    simp only [SphereFraming.project_vector,p,q]
  refine ⟨S,u,s,?_⟩
  unfold InChart
  rw [← v,← w]
  exact m

theorem by_motion (H : RibbonMotion F G) (u : Computes F col d) : Computes G col d := by
  have m : Varies H.field := H.regular
  have v := same_data (G:=H.field 0) (fun i t => (H.start i t).symm)
    (fun i t => (H.first i t).symm) u
  exact same_data H.finish H.last ((m.iff 0 1 col d).mp v)

theorem by_relabel {N : SphereLink B} {V : SphereFraming N} {b : B → D}
    (h : Reparametrization F V col b) (q : Computes V b d) : Computes F col d := by
  obtain ⟨S,u,s,v⟩ := q
  have p : L.Avoids S := by
    intro i t
    rw [← h.traces]
    exact u _ _
  let φ : B → ℝ → ℝ := fun j => h.angle (h.components.symm j)
  have a := ((of_smooth (V.project S u)).retime_iff (φ:=φ) (col:=b) (d:=d)
    (fun j => (h.smooth _).continuous) (fun j => (h.angle _).strictMono) (fun j => h.degree _)).mpr v
  have z := a.relabel h.components
  have m : (fun j => (N.project S u).curve j ∘ φ j) ∘ h.components =
      (L.project S p).curve := by
    funext i t
    simp only [comp_apply,φ,Equiv.symm_apply_apply,SphereLink.project_curve,h.traces]
  have r : (fun j => (V.project S u).vector j ∘ φ j) ∘ h.components =
      (F.project S p).vector := by
    funext i t
    simp only [comp_apply,φ,Equiv.symm_apply_apply,SphereFraming.project_vector,h.traces,h.vectors]
  rw [m,r,show b ∘ h.components = col from funext h.colors] at z
  exact ⟨S,p,s,z⟩

def representativeDiagram (X : Colored D) : FramedLink D := (computes X.frame X.color).choose

theorem representative_spec (X : Colored D) :
    Computes X.frame X.color (representativeDiagram X) := (computes X.frame X.color).choose_spec

theorem step_preserves {X Y : Colored D} (h : Step X Y) :
    representativeDiagram X = representativeDiagram Y := by
  have a := representative_spec X
  have b := representative_spec Y
  cases h with
  | move c h => exact (by_motion h a).unique b
  | relabel h => exact a.unique (by_relabel h b)

def canonical (X : SphericalLinks.Class D) : FramedLink D :=
  Quot.lift representativeDiagram (fun _ _ => step_preserves) X

theorem canonical_spec (F : SphereFraming L) (col : C → D) :
    Computes F col (canonical (classOf F col)) := representative_spec (labeled F col)

theorem Computes.eq (h : Computes F col d) : d = canonical (classOf F col) :=
  h.unique (canonical_spec F col)

end LeanK6.Divisibility.StereoChange
end

