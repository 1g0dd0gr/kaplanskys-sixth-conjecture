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

public import LeanK6.Moduli.RootStacks.Equations.Bundle
public import LeanK6.Moduli.RootStacks.Equations.FiniteDiagonal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
variable {m r : ℕ} {T : Tree m}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

open Affine

namespace Gather

variable {I : Type} [Finite I] (A : I → Affine)

theorem pull_component (φ : R →ₐ[ℂ] S) (hφ : Function.Injective φ)
    (i : I) (x : (space A).Pt R) (y : (A i).Pt S)
    (e : (inc A i).app y = push φ x) :
    ∃ u : (A i).Pt R, (inc A i).app u = x ∧ push φ u = y := by
  have h : tag A x i = 1 := hφ (by rw [← tag_push,← e,tag_same,map_one])
  obtain ⟨u,b⟩ := factor A x i (by rw [h]; exact isUnit_one)
  exact ⟨u,b,inc_injective A i (by dsimp only; rw [← Regular.push_app,b,← e])⟩

end Gather

namespace Bundle

theorem uniqueness (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    UniqueDiagonalExtension (source m r) (target m r) := by
  intro K _ _ O _ _ x y a e f
  obtain ⟨⟨i,j⟩,z,rfl⟩ := Gather.factor_domain (Pair r) a
  change (source m r).app ((arrowIn r i j).app z) = _ at e
  change (target m r).app ((arrowIn r i j).app z) = _ at f
  rw [source_in] at e
  rw [target_in] at f
  let g := IsScalarTower.toAlgHom ℂ O K
  have hg : Function.Injective g := fun _ _ k => Subtype.ext k
  obtain ⟨u,hx,hu⟩ := Gather.pull_component (Object r) g hg i x _ e
  obtain ⟨v,hy,hv⟩ := Gather.pull_component (Object r) g hg j y _ f
  obtain ⟨w,⟨s,t,k⟩,_⟩ := valuative_diagonal O u v z hu.symm hv.symm
  have b : generic O ((arrowIn r i j).app w) = (arrowIn r i j).app z := by
    rw [Regular.generic_app,k]
  exact ⟨(arrowIn r i j).app w,⟨by rw [source_in,s]; exact hx,by rw [target_in,t]; exact hy,b⟩,
    fun _ h => generic_injective O (h.2.2.trans b.symm)⟩

theorem finite (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] : FiniteDiagonal (source m r) (target m r) :=
  (uniqueness m r).finite

end Bundle

end LeanK6.Divisibility.RootAlgebra
end
