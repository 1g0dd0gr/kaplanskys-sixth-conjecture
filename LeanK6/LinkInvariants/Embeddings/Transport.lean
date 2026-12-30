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
public import LeanK6.LinkInvariants.Embeddings.Presentation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.Spatial

open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.LinkPosition

variable {C : Type*} {n : ℕ}

open Set

def original (L : SphereLink C) (c : C) (t : ℝ) : S3 :=
  ⟨L.curve c t,Metric.mem_sphere.mpr (by rw [dist_zero_right,L.unit])⟩

variable [TopologicalSpace C] [NeZero n] {L : SphereLink C} {F : SphereFraming L}
  {S : Stereo} {h : L.Avoids S} {δ : ℝ} {v w : C → Fin n → E3}

namespace Band

variable (b : Band F S h δ v w) {i j : Vertex C n} {t u y : ℝ}

def transported (i : Vertex C n) (t : ℝ) : E3 :=
  S.forward (b.isotopy.flow 1 (original L i.1 (((i.2.val : ℝ) + t) / n)) : E4)

theorem transported_eq (i : Vertex C n) (ht : t ∈ Icc (0 : ℝ) 1) :
    b.transported i t = point v i t := by
  let s := ((i.2.val : ℝ) + t) / n
  have eq : original L i.1 s = L.approximation S h v 0 (i.1,(s : AddCircle (1 : ℝ))) :=
    Subtype.ext (L.approximation_zero S h v i.1 s).symm
  change S.forward (b.isotopy.flow 1 (original L i.1 s) : E4) = _
  rw [eq,b.core_track,Set.Icc.coe_one]
  exact L.approximation_one_edge S h v i.1 i.2 ht

def OnLevel (i : Vertex C n) (y t : ℝ) : Prop :=
  t ∈ Ioo (0 : ℝ) 1 ∧ b.transported i t 1 = y

theorem onLevel_iff (i : Vertex C n) (y t : ℝ) : b.OnLevel i y t ↔ AtHeight v i y t := by
  unfold OnLevel AtHeight
  exact and_congr_right fun ht => by rw [b.transported_eq i (Ioo_subset_Icc_self ht)]

theorem active_iff (i : Vertex C n) (y : ℝ) :
    Active (cycle C n) (yCoord v) i y ↔ ∃! t, b.OnLevel i y t := by
  simp only [b.onLevel_iff]
  exact b.toPolygon.active_iff

theorem hit_iff (i j : Vertex C n) (y : ℝ) :
    Hit (cycle C n) (xCoord v) (yCoord v) i j y ↔ i ≠ j ∧
      ∃ t u, b.OnLevel i y t ∧ b.OnLevel j y u ∧ b.transported i t 0 = b.transported j u 0 := by
  rw [b.toPolygon.hit_iff]
  simp only [b.onLevel_iff]
  refine and_congr_right fun _ => exists_congr fun t => exists_congr fun u =>
    and_congr_right fun ai => and_congr_right fun aj => ?_
  rw [b.transported_eq i (Ioo_subset_Icc_self ai.1),b.transported_eq j (Ioo_subset_Icc_self aj.1)]

variable [Finite C] {es : List (Event (Vertex C n))}

theorem cut (T : Sweep b.toPolygon es) (g : ¬Critical (cycle C n) (xCoord v) (yCoord v) y) :
    ∃ pre post state, es = pre ++ post ∧
      (∀ e ∈ pre, e.height < y) ∧ (∀ e ∈ post, y < e.height) ∧
      Runs [] pre state ∧ Runs state post [] ∧
      (∀ i, i ∈ state ↔ ∃! t, b.OnLevel i y t) ∧
      state.Pairwise (fun i j => ∀ t u, b.OnLevel i y t → b.OnLevel j y u →
        b.transported i t 0 < b.transported j u 0) := by
  obtain ⟨pre,post,state,e,a,c,d,f,mem,sorted⟩ := T.cut g
  refine ⟨pre,post,state,e,a,c,d,f,?_,?_⟩
  · simpa only [b.onLevel_iff] using mem
  · apply sorted.imp
    intro i j lt t u ai aj
    rw [b.transported_eq i (Ioo_subset_Icc_self ai.1),b.transported_eq j (Ioo_subset_Icc_self aj.1)]
    exact lt t u ((b.onLevel_iff i y t).mp ai) ((b.onLevel_iff j y u).mp aj)

theorem crossing (T : Sweep b.toPolygon es) {e : Event (Vertex C n)} {over : Bool}
    (he : e ∈ es) (eq : e.move = .cross i j over)
    (ai : b.OnLevel i e.height t) (aj : b.OnLevel j e.height u) :
    b.transported i t 0 = b.transported j u 0 ∧
      if over then b.transported j u 2 < b.transported i t 2
      else b.transported i t 2 < b.transported j u 2 := by
  rw [b.transported_eq i (Ioo_subset_Icc_self ai.1),b.transported_eq j (Ioo_subset_Icc_self aj.1)]
  exact T.cross he eq ((b.onLevel_iff i _ t).mp ai) ((b.onLevel_iff j _ u).mp aj)

theorem crossing_event (T : Sweep b.toPolygon es) (ne : i ≠ j) (ai : b.OnLevel i y t)
    (aj : b.OnLevel j y u) (eq : b.transported i t 0 = b.transported j u 0) :
    ∃! e, e ∈ es ∧ e.height = y ∧
      ∃ k l over, e.move = .cross k l over ∧ EdgeEq i j k l := by
  rw [b.transported_eq i (Ioo_subset_Icc_self ai.1),b.transported_eq j (Ioo_subset_Icc_self aj.1)] at eq
  exact T.cross_event ne ((b.onLevel_iff i y t).mp ai) ((b.onLevel_iff j y u).mp aj) eq

end Band

end LeanK6.Divisibility.Spatial
end

