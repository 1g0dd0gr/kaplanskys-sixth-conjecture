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

public import LeanK6.LinkInvariants.LinkGeometry.Germ
public import Mathlib.Topology.Covering.AddCircle

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Geometry
open LinkApprox LinkLimit SphericalLinks Framing Regularization LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical ContDiff RealInnerProductSpace
variable {m n : ℕ} {s t u r a b d ε : ℝ} {I J : Type*} {l : Filter I} {k : Filter J}
    {C D B : Type} {S : Stereo} {L M : C1Link C E3}

variable {f : C → ℝ → E3} {g : B → ℝ → E3}
    {col : C → D} {paint : B → D} {φ : ℝ → ℝ} {c : C} {d : B}

theorem lifts [Finite B] (h : Core g) {p : ℝ → E3} (a : Continuous p)
    (u : ∀ t, ∃ d s, p t = g d s) : ∃ d φ, Continuous φ ∧ ∀ t, p t = g d (φ t) := by
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have m : ∀ t, ∃ x : Circles B, onCircles g x = p t := by
    intro t
    obtain ⟨d,s,q⟩ := u t
    exact ⟨(d,(s:AddCircle (1:ℝ))), (onCircles_coe h.per d s).trans q.symm⟩
  choose z e using m
  have b := continuous_onCircles h.per h.cont
  have v : Continuous z := (b.isClosedEmbedding (h.emb.injective h.per)).isEmbedding.continuous_iff.mpr
    (show Continuous (onCircles g ∘ z) from (show onCircles g ∘ z = p from funext e).symm ▸ a)
  have k := (IsLocallyConstant.iff_continuous _).mpr v.fst
  obtain ⟨x,r⟩ := QuotientAddGroup.mk_surjective (z 0).2
  obtain ⟨A,⟨_,w⟩,_⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts
    ⟨fun t => (z t).2,v.snd⟩ 0 x r
  refine ⟨(z 0).1,A,A.continuous,fun t => ?_⟩
  have j : z t = ((z 0).1,(A t:AddCircle (1:ℝ))) :=
    Prod.ext (k.apply_eq_of_preconnectedSpace t 0) (congrFun w t).symm
  exact (e t).symm.trans ((congrArg (onCircles g) j).trans (onCircles_coe h.per _ _))

theorem degree_one (a : Core f) (b : Core g) (p : Continuous φ) (m : StrictMono φ)
    (w : ∀ t, f c t = g d (φ t)) (t : ℝ) : φ (t+1) = φ t + 1 := by
  obtain ⟨_,k,e⟩ := b.emb d d (φ (t+1)) (φ t)
    ((w (t+1)).symm.trans ((a.per c t).trans (w t)))
  have r : φ t < φ (t+1) := m (by linarith)
  have v : 1 ≤ k := by exact Int.add_one_le_of_lt (by exact_mod_cast (show (0:ℝ) < k by linarith))
  have z : φ t + 1 ≤ φ (t+1) := by rw [e];gcongr;exact_mod_cast v
  by_contra j
  obtain ⟨s,hs,u⟩ := intermediate_value_Icc (show t ≤ t+1 by linarith)
    p.continuousOn (show φ t+1 ∈ Icc (φ t) (φ (t+1)) from ⟨by linarith,z⟩)
  have ne : s ≠ t := fun h => by rw [h] at u;linarith
  have nw : s ≠ t+1 := fun h => j (h ▸ u)
  obtain ⟨_,l,g⟩ := a.emb c c s t (by rw [w,w,u,b.per d])
  have i : (0:ℤ) < l := by exact_mod_cast (show (0:ℝ) < l by linarith [hs.1.lt_of_ne (Ne.symm ne)])
  have j : l < 1 := by exact_mod_cast (show (l:ℝ) < 1 by linarith [hs.2.lt_of_ne nw])
  omega

theorem arc_range (p : Continuous φ) (e : ∀ t, φ (t+1) = φ t + 1) (t : ℝ) :
    ∃ s, ∃ k : ℤ, φ s = t+k := by
  obtain ⟨s,_,h⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 0+1 by linarith) p.continuousOn
    (show t + ↑⌈φ 0 - t⌉ ∈ Icc (φ 0) (φ (0 + 1)) by
      rw [e]
      exact ⟨by linarith [Int.le_ceil (φ 0-t)],by linarith [Int.ceil_lt_add_one (φ 0-t)]⟩)
  exact ⟨s,_,h⟩

end LeanK6.Divisibility.Geometry
end

