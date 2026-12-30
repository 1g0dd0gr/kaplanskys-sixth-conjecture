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

public import LeanK6.Rigidity.BoundaryArcs.BranchRead
public import LeanK6.Rigidity.Cohomology.Sphere.Transversals

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6900
set_option synthInstance.maxHeartbeats 180000

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Filter Set Metric Topology
open scoped Classical BigOperators Topology
open SNC

namespace Branch
open Algebraic
set_option linter.unusedSectionVars false

variable {α : Type*} {p : List α} {h : 3 ≤ p.length}
  {D : InitialCompactification p h} {L : LinearSystem p h D}
  {c n : ℕ} [NeZero c] {P : Patch (Fin c) (Fin n → ℂ) L.includeX}
  (i : Fin c)

theorem at_point (B : Chart L P.whole) {U : Set L.Space}
    (G : Stratum P i U) {y : L.Space} (hy : y ∈ U) :
    ∃ z : Offset c n, P.whole (fill z i origin) = y ∧ B.Transversal z i := by
  obtain ⟨z,hz⟩ := (G.points y).mp hy
  refine ⟨z,hz,Chart.at_general z i B G ?_⟩
  rwa [hz]

theorem sweep_eq (z z' : Offset c n)
    (e : P.whole (fill z i origin) = P.whole (fill z' i origin)) :
    sweep z i = sweep z' i := by
  have a := P.full.injective e
  apply ContinuousMap.ext
  intro t
  have b : z.2 = z'.2 := congrArg (fun x : Room c n => x.2) a
  refine Prod.ext ?_ b
  funext k
  by_cases hk : k=i
  · simp [sweep,hk]
  · have d := congrArg (fun x : Room c n => (x.1 k).val) a
    change ((fill z i origin).1 k).val = ((fill z' i origin).1 k).val at d
    rw [fill_eq,fill_eq,ite_eq_right hk,ite_eq_right hk] at d
    simp [sweep,hk,Subtype.ext d]

theorem standard :
    sweep (SNC.middle (Fin c), (0:Fin n → ℂ)) i = pin 0 i := by
  apply ContinuousMap.ext
  intro t
  refine Prod.ext ?_ rfl
  funext k
  by_cases hk : k=i <;> simp [sweep,hk,pin,SNC.middle]

end Branch

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
