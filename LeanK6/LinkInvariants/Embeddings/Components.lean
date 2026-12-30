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
public import LeanK6.LinkInvariants.Embeddings.Embedding

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.Spatial

open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.LinkPosition

variable {C : Type*} {n : ℕ}

open LeanK6.Statements.Links

variable [NeZero n]

def componentIndex (C : Type*) (n : ℕ) [NeZero n] : Components (cycle C n) → C :=
  Quot.lift Prod.fst (fun i j e => show (cycle C n i).1 = j.1 from congrArg Prod.fst e)

theorem cycle_component (c : C) (k : Fin n) :
    component (cycle C n) (c,k) = component (cycle C n) (firstEdge n c) := by
  have a : ∀ m : ℕ, component (cycle C n) (c,vertexIndex n (m : ℤ)) =
      component (cycle C n) (firstEdge n c) := by
    intro m
    induction m with
    | zero =>
      have e : vertexIndex n 0 = (0 : Fin n) := vertexIndex_coe (0 : Fin n)
      simp [firstEdge,e]
    | succ m ih => rw [Nat.cast_succ,Framing.index_succ,← cycle_apply,component_next,ih]
  simpa only [vertexIndex_coe] using a k.val

def cycleComponents (C : Type*) (n : ℕ) [NeZero n] : Components (cycle C n) ≃ C where
  toFun := componentIndex C n
  invFun := fun c => component (cycle C n) (firstEdge n c)
  left_inv j := Quot.inductionOn j (fun i => (cycle_component i.1 i.2).symm)
  right_inv _ := rfl

theorem component_iff (i j : Vertex C n) :
    component (cycle C n) i = component (cycle C n) j ↔ i.1 = j.1 := by
  constructor
  · exact fun e => congrArg (componentIndex C n) e
  · exact fun e => (cycleComponents C n).injective e

theorem one_mark (i : Vertex C n) :
    ∃! c : C, component (cycle C n) (firstEdge n c) = component (cycle C n) i :=
  ⟨i.1,(cycle_component i.1 i.2).symm,fun _ e => (component_iff _ _).mp e⟩

variable {v v' : C → Fin n → E3} [Finite C] {A : Type}

theorem coordinate_stability (p : Polygon v) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v' : C → Fin n → E3, (∀ c j, dist (v' c j) (v c j) < ε) →
      Signs (cycle C n) (xCoord v) (yCoord v) (zCoord v) (xCoord v') (yCoord v') (zCoord v') := by
  obtain ⟨ε,hε,sign⟩ := signs_radius p.regular p.short (zCoord v)
  refine ⟨ε,hε,fun v' h => ?_⟩
  have q (i : Vertex C n) (d : Fin 3) : |v' i.1 i.2 d - v i.1 i.2 d| < ε := by
    rw [← Real.dist_eq]
    exact (PiLp.dist_apply_le _ _ d).trans_lt (h i.1 i.2)
  exact sign _ _ _ (fun i => q i 0) (fun i => q i 1) (fun i => q i 2)

theorem Polygon.stable_neighborhood (p : Polygon v) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v' : C → Fin n → E3, (∀ c j, dist (v' c j) (v c j) < ε) →
      ∃ q : Polygon v',
        q.events = p.events.map (reheight (cycle C n) (xCoord v') (yCoord v')) ∧
        ∀ {A : Type} (color : C → A) (k : C → ℤ), q.link color k = p.link color k := by
  obtain ⟨ε,hε,hs⟩ := coordinate_stability p
  refine ⟨ε,hε,fun v' near => ?_⟩
  have S := hs v' near
  let q : Polygon v' := ⟨p.count,S.target,xyRegular.embedded S.target p.count (S.spatial p.disjoint)⟩
  refine ⟨q,q.swept.trace.determined (S.trace p.disjoint.depth p.swept.trace) q.regular q.short,?_⟩
  exact fun color k => (S.correctedLink_eq p.disjoint (along_cycle n color) (offsets n k)).symm

theorem Polygon.stable (p : Polygon v) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v' : C → Fin n → E3, (∀ c j, dist (v' c j) (v c j) < ε) →
      Embedded (fun c => polygonFin (v' c)) → ∃ q : Polygon v',
        q.events = p.events.map (reheight (cycle C n) (xCoord v') (yCoord v')) ∧
        ∀ {A : Type} (color : C → A) (k : C → ℤ), q.link color k = p.link color k := by
  obtain ⟨ε,hε,hs⟩ := p.stable_neighborhood
  exact ⟨ε,hε,fun v' near _ => hs v' near⟩

theorem Mesh.stable_neighborhood [TopologicalSpace C] {L : SphereLink C} {F : SphereFraming L}
    {S : Stereo} {h : L.Avoids S} {δ : ℝ} {w : C → Fin n → E3}
    (m : Mesh F S h δ n) (a : Approximation F S h δ v w) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v' w' : C → Fin n → E3, (∀ c j, dist (v' c j) (v c j) < ε) →
      (∀ c, NearbyFin ((L.project S h).curve c) (v' c)) →
      (∀ c, NearbyFin ((F.project S h).vector c) (w' c)) →
      ∃ b : Approximation F S h δ v' w',
        ∀ {A : Type} (color : C → A) (k : C → ℤ), b.toPolygon.link color k = a.toPolygon.link color k := by
  obtain ⟨ε,hε,hs⟩ := a.toPolygon.stable_neighborhood
  refine ⟨ε,hε,fun v' w' near hv hw => ?_⟩
  obtain ⟨q,_,hq⟩ := hs v' near
  exact ⟨m.realize v' w' q.regular hv hw,hq⟩

end LeanK6.Divisibility.Spatial
end

