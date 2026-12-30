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

public import LeanK6.Rigidity.SphereComparisons.PostLattice
public import LeanK6.Rigidity.SphereComparisons.PostChange
public import LeanK6.Rigidity.SphereComparisons.FramingValue
public import LeanK6.InvariantTensors.Contractions.Meridian

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 5800
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5100

/-! §5.1. A closed coloured braid and its framing factor.

All multiplicity matrices use the same basis over the algebraic numbers.
The complex comparison supplies the lattice after a common pure power.
The local comparison computes the trace in the spherical structure. -/
noncomputable section
open Module Coalgebra HopfAlgebra
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.GroundField LeanK6.TraceBounds.AntipodeTrace LeanK6.IntegralTensors

variable {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (f : AlgebraicClosure ℚ →+* ℂ) (p : ℕ) [Fact p.Prime]
  {J₀ Jc Jp : Type*} [Ring J₀] [Ring Jc] [Ring Jp]
  [HopfAlgebra (AlgebraicClosure ℚ) J₀] [HopfAlgebra ℂ Jc] [HopfAlgebra (PadicAlgCl p) Jp]
  (e₀ : J₀ ≃ₐ[AlgebraicClosure ℚ] SplitAlg (AlgebraicClosure ℚ) d)
  (T₀ : Crossing (AlgebraicClosure ℚ) J₀)
  (ec : Jc ≃ₐ[ℂ] SplitAlg ℂ d) (Tc : Crossing ℂ Jc)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A:=Jc)))
  (H : Integral ℂ Jc) (m : ℕ) (high : HighLattice ec Tc m)
  (e : Jp ≃ₐ[PadicAlgCl p] SplitAlg (PadicAlgCl p) d) (T : Crossing (PadicAlgCl p) Jp)
  (Dc : WordChange f e₀ ec T₀ Tc) (Dp : WordChange (localEmbedding p) e₀ e T₀ T)
  (w : List (Fin n))
  (β : (word e w).X ≃ₗ[PadicAlgCl p] (word e w).X)
  (hβ : Moves e T (p:=w) (q:=w) β)
  (θ : PadicAlgCl p) (r : ℕ) (hr : 0 < r) (hθ : θ ^ r = 1)

include hs H high Dc Dp hβ hr hθ

theorem closed_braid :
    ClosedBraid f p (θ * LinearMap.trace (PadicAlgCl p) _ β.toLinearMap) := by
  obtain ⟨g, hg⟩ := artinLoops_surj (letter e) T w ⟨β, hβ⟩
  have eq : β = (artinLoops e T w g).val := (congrArg Subtype.val hg).symm
  let s := fun i =>
    finrank (AlgebraicClosure ℚ) (intertwinerSpace e₀ i (word e₀ w).act)
  let b := fun i : Fin n =>
    finBasis (AlgebraicClosure ℚ) (intertwinerSpace e₀ i (word e₀ w).act)
  let B := fun i => LinearMap.toMatrix (b i) (b i) (postcompositionAction e₀ T₀ i w g)
  choose bc hc using fun i => Dc.post_baseChange w i (b i)
  choose bp hp using fun i => Dp.post_baseChange w i (b i)
  obtain ⟨l, q, hl, _, hP⟩ := post_pure_padded ec Tc hs H m high w g s bc
  obtain ⟨t, ht, hm⟩ := framing_value (localEmbedding p) θ r hr hθ
  refine ⟨n, s, d, fun _ => l, q, B, t, r, hr, ht, fun _ => hl, ?_, ?_⟩
  · intro i
    rw [show (B i).map f = _ from hc i g]
    exact hP i
  rw [hm, eq, loop_trace]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show (B i).map (localEmbedding p) = _ from hp i g,
    ← LinearMap.trace_eq_matrix_trace _ (bp i)]

theorem link_value :
    LinkValue f p (θ * LinearMap.trace (PadicAlgCl p) _ β.toLinearMap) := by
  let x := θ * LinearMap.trace (PadicAlgCl p) _ β.toLinearMap
  refine ⟨1, 0, fun _ => 1, fun _ => x, fun _ => ?_, by simp [x]⟩
  exact closed_braid f p e₀ T₀ ec Tc hs H m high e T Dc Dp w β hβ θ r hr hθ

theorem closed_integral :
    LeanK6.TracePairing.AtLeast (finiteValue p) 0
      (θ * LinearMap.trace (PadicAlgCl p) _ β.toLinearMap) :=
  closedBraid_integral f p _
    (closed_braid f p e₀ T₀ ec Tc hs H m high e T Dc Dp w β hβ θ r hr hθ)

end LeanK6.ColoredSpheres.Braid.RibbonOperators
end
