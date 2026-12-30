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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionMedian

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered

namespace Contraction

variable {R K : Type} [CommRing R] [Field K] {m : ℕ}
variable {P : Patch m R} {q : P.Needle} {f : R →+* K} {D : Distance m}

namespace Patch.Median

variable (M : Median P q f)

abbrev Point := M.cover.V →ₐ[K] K

def reaches (i : Option (Fin m)) (w : M.Point) : Prop :=
  (∀ z, f (P.marks i z) = w (M.v z)) ∨
    ∃ (B : Component P K) (u v : B.cover.V →ₐ[K] K), IsUnit (B.u q.t) ∧
      (∀ z, f (P.marks i z) = u (B.v z)) ∧ ∀ z, v (B.v z) = w (M.v z)

theorem value {i : Option (Fin m)} {w : M.Point} (h : M.reaches i w)
    (z : P.FunctionPair) (hq : z.toPole = q) :
    f (P.marks i z.z) = w (M.v z.z) := by
  rcases h with h|⟨B,u,v,hB,e,g⟩
  · exact h z.z
  have ht : z.t = q.t := congrArg Pole.t hq
  obtain ⟨b,hb⟩ := B.constant z (ht.symm ▸ hB)
  rw [e,← g,hb,u.commutes,v.commutes]

theorem distinct {i j : Option (Fin m)} {u v : M.Point} (hi : M.reaches i u)
    (hj : M.reaches j v) (ne : u ≠ v) (z : P.FunctionPair) (hq : z.toPole = q) :
    f (P.marks i z.z) ≠ f (P.marks j z.z) := by
  obtain ⟨a,b,ha,e⟩ := M.affine z hq
  rw [M.value hi _ hq,M.value hj _ hq,e,map_add,map_add,map_mul,map_mul,
    u.commutes,v.commutes,u.commutes,v.commutes]
  obtain ⟨g,hg⟩ := M.away
  exact fun h => ne (hg.point_ext (mul_left_cancel₀ ha (add_right_cancel h)))

def separates (D : Distance m) : Prop :=
  ∃ (a b c : M.Point), M.reaches D.a a ∧ M.reaches D.b b ∧ M.reaches none c ∧
    b ≠ a ∧ b ≠ c ∧ a ≠ c

end Patch.Median

namespace Patch

def geometric (P : Patch m R) (D : Distance m) (q : P.Needle) : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (f : R →+* K),
    ∃ M : Median P q f, M.separates D

theorem geometric.admissible (h : P.geometric D q) : P.admissible D q := by
  let z := q.pencil P.acyclic
  have hq : z.toPole = q := q.pencil_pole P.acyclic
  constructor
  · apply isUnit_of_geometric
    intro K _ _ f
    obtain ⟨M,a,b,c,ha,hb,_,e,_,_⟩ := h K f
    rw [map_sub]
    exact sub_ne_zero.mpr (M.distinct hb ha e z hq)
  constructor
  · apply isUnit_of_geometric
    intro K _ _ f
    obtain ⟨M,a,b,c,_,hb,hc,_,e,_⟩ := h K f
    rw [map_sub]
    exact sub_ne_zero.mpr (M.distinct hb hc e z hq)
  · apply isUnit_of_geometric
    intro K _ _ f
    obtain ⟨M,a,b,c,ha,_,hc,_,_,e⟩ := h K f
    rw [map_sub]
    exact sub_ne_zero.mpr (M.distinct ha hc e z hq)

end Patch

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
