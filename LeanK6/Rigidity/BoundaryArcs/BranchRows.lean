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

public import LeanK6.Rigidity.BoundaryArcs.BranchStrata
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.TangentRows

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

variable {α : Type*} {p : List α} {h : 3 ≤ p.length}
  {D : InitialCompactification p h} (L : LinearSystem p h D)

abbrev Vector (c n : ℕ) := (Fin c → ℂ) × (Fin n → ℂ)
abbrev Room (c n : ℕ) := Poly (Fin c) false × (Fin n → ℂ)
abbrev Offset (c n : ℕ) := Poly (Fin c) true × (Fin n → ℂ)

structure Chart {c n : ℕ} (w : C(Room c n,L.Space)) where
  pivot : L.Index
  nonzero : ∀ z, (w z).val pivot pivot ≠ 0
  normal : Fin c → MvPolynomial L.Index ℂ
  radius : ℝ
  pos : 0 < radius
  parameter : ∀ z i,
    MvPolynomial.eval (L.pivotVec pivot (w z)) (normal i) = (radius:ℂ) * (z.1 i).val
  inverse : Vector c n → (L.Index → ℂ)
  analytic : ∀ z ∈ Metric.ball (0:Vector c n) 1, AnalyticAt ℂ inverse z
  reads : ∀ z, L.pivotVec pivot (w z) = inverse (ballReparam c n z).val

variable {L} {c n : ℕ} {w : C(Room c n,L.Space)}

namespace Chart
variable (A : Chart L w) (z : Offset c n) (i : Fin c)

def equation (y : L.Space) (k : Fin c) :=
  MvPolynomial.eval (L.pivotVec A.pivot y) (A.normal k)

theorem equation_eq (x : Room c n) (k : Fin c) :
    A.equation (w x) k = (A.radius:ℂ) * (x.1 k).val := A.parameter x k

theorem radius_ne : (A.radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr A.pos.ne'

theorem vanishes (x : Room c n) (k : Fin c) :
    A.equation (w x) k = 0 ↔ (x.1 k).val = 0 := by
  rw [equation_eq,mul_eq_zero,or_iff_right A.radius_ne]

def pull (t : ℂ) : ℂ := A.equation (w (fill z i (extendDisk t))) i

theorem pull_eq (t : ℂ) (ht : t ∈ window false) :
    A.pull z i t = (A.radius : ℂ) * t := by
  rw [pull,equation_eq,transverse z i t ht]

theorem pull_linear (u : Disk) :
    A.pull z i =ᶠ[𝓝 u.val] (fun t : ℂ => (A.radius : ℂ) * t) := by
  filter_upwards [(window_open false).mem_nhds u.property] with t ht
  exact A.pull_eq z i t ht

theorem derivative :
    HasDerivAt (A.pull z i) (A.radius : ℂ) 0 := by
  have g : HasDerivAt (fun t : ℂ => (A.radius : ℂ) * t) (A.radius : ℂ) 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0:ℂ)).const_mul (A.radius:ℂ)
  exact g.congr_of_eventuallyEq (A.pull_linear z i origin)

theorem pull_analytic (u : Disk) : AnalyticAt ℂ (A.pull z i) u.val := by
  exact (analyticAt_const.mul analyticAt_id).congr (A.pull_linear z i u).symm

structure Transversal : Prop where
  center : A.equation (w (fill z i origin)) i = 0
  away : ∀ k, k ≠ i → A.equation (w (fill z i origin)) k ≠ 0
  simple : HasDerivAt (A.pull z i) (A.radius:ℂ) 0
  nonzero : deriv (A.pull z i) 0 ≠ 0
  regular : ∀ u : Disk, AnalyticAt ℂ (A.pull z i) u.val

theorem at_general [NeZero c] {P : Patch (Fin c) (Fin n → ℂ) L.includeX}
    (B : Chart L P.whole) {U : Set L.Space} (G : Stratum P i U)
    (hz : P.whole (fill z i origin) ∈ U) : B.Transversal z i := by
  refine ⟨?_,?_,B.derivative z i,?_,B.pull_analytic z i⟩
  · obtain ⟨V,_,e⟩ := G.relative
    rw [e] at hz
    exact (B.vanishes _ i).mpr ((on_divisor P i _).mp hz.1)
  · intro k hk h
    exact Set.disjoint_left.mp (G.away k hk) hz
      ((on_divisor P k _).mpr ((B.vanishes _ k).mp h))
  · rw [(B.derivative z i).deriv]
    exact B.radius_ne

end Chart

end Branch

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
