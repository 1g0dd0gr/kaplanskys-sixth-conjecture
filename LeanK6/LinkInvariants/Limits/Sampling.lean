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

public import LeanK6.LinkInvariants.Limits.Admissible

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.LinkLimit
open Slabs Refinement LinkApprox Framing Spatial LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical
variable {I J C E : Type*} {l : Filter I} {k : Filter J} {a b c d x t u r s : ℝ}
    {n m : ℕ} [NeZero n] [NeZero m] {D : Type}


def sample (n : ℕ) (f g : C → ℝ → E3) : MeshState C n :=
  (fun c => samplesFin (f c) n,fun c => samplesFin (g c) n)

def joinMesh (p q : MeshState C n) (r : ℝ) : MeshState C n :=
  (fun c j => blend (p.1 c j) (q.1 c j) r, fun c j => blend (p.2 c j) (q.2 c j) r)

omit [NeZero n] in
@[simp] theorem joinMesh_zero (p q : MeshState C n) : joinMesh p q 0 = p := by
  simp [joinMesh]

omit [NeZero n] in
@[simp] theorem joinMesh_one (p q : MeshState C n) : joinMesh p q 1 = q := by
  simp [joinMesh]

omit [NeZero n] in
theorem continuous_joinMesh (p q : MeshState C n) : Continuous (joinMesh p q) := by
  unfold joinMesh blend
  fun_prop

theorem joinMesh_reads [Finite C] {p q : MeshState C n} {col : C → D} {d : FramedLink D}
    (a : ∀ r ∈ Icc (0 : ℝ) 1, Admissible (joinMesh p q r)) (h : Reads p col d) :
    Reads q col d := by
  apply connected_read ((isPreconnected_Icc : IsPreconnected (Icc (0:ℝ) 1)).image _ (continuous_joinMesh p q).continuousOn)
    ⟨0,by simp⟩ ⟨1,by simp⟩ _ h
  rintro _ ⟨r,hr,rfl⟩
  exact a r hr

theorem polygonFin_blend (v w : Fin n → E3) (r : ℝ) :
    polygonFin (fun j => blend (v j) (w j) r) =
      fun t => blend (polygonFin v t) (polygonFin w t) r := by
  funext t
  unfold polygonFin polygon interpolate repeatVertices blend
  module

variable {F G : I → C → ℝ → E3} {f g : C → ℝ → E3} {L : C → ℝ → Test}
  {N M : I → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (M i)]

abbrev Tends (l : Filter I) (p : (i : I) → MeshState C (N i)) (f g : C → ℝ → E3)
    (L : C → ℝ → Test) :=
  Approaches l (fun i => polylines (p i).1) (fun i => polylines (p i).2) f g L

theorem sample_tends (h : Approaches l F G f g L)
    (p : ∀ i c, Periodic (F i c) 1) (q : ∀ i c, Periodic (G i c) 1)
    (hn : Tendsto N l atTop) :
    Tends l (fun i => sample (N i) (F i) (G i)) f g L := by
  unfold Tends polylines
  simp only [sample,fun i c => polygonFin_samples (n:=N i) (p i c),fun i c => polygonFin_samples (n:=N i) (q i c)]
  exact h.secants hn

variable {p q : (i : I) → MeshState C (N i)}

theorem Tends.subdivision (h : Tends l p f g L) (M : I → ℕ) [∀ i, NeZero (M i)] :
    Tends l (fun i => subdivide (M i) (p i)) f g L := by
  unfold Tends polylines
  simp only [subdivide,polygon_divide]
  exact h

theorem Tends.join (h : Tends l p f g L) (a : Tends l q f g L)
    {R : I → ℝ} (r : ∀ᶠ i in l, R i ∈ Icc (0 : ℝ) 1) :
    Tends l (fun i => joinMesh (p i) (q i) (R i)) f g L := by
  unfold Tends polylines
  simp only [joinMesh,polygonFin_blend]
  exact Approaches.blend h a r

theorem Tends.eventually [Finite C] (h : Tends l p f g L) (hn : Tendsto N l atTop)
    (e : Embedded f) : ∀ᶠ i in l, Admissible (p i) := admissible (p:=p) h hn e

end LeanK6.Divisibility.LinkLimit
end

