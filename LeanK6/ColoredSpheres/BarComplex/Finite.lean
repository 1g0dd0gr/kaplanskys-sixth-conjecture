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

public import LeanK6.ColoredSpheres.BarComplex.Scalar

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# Finiteness for homology computed using an arbitrary projective resolution

The finite endomorphisms of the resolution distribute over the
balanced product to give finite endomorphisms of the cycle module
which induce the identity modulo boundaries.
-/
noncomputable section
open Module LinearMap
namespace LeanK6.ColoredSpheres.Bar
attribute [local instance low] tensModule

variable (k R U : Type*) {T : Type*} [Field k] [Ring T] [CommRing R] [Algebra k T]
  [AddCommGroup U] [Module k U] [Module R U] [Module Tᵐᵒᵖ U]
  [SMulCommClass k R U] [SMulCommClass R Tᵐᵒᵖ U]
  {Q : ℕ → Type*} [∀ n, AddCommGroup (Q n)] [∀ n, Module T (Q n)]
  [∀ n, Module k (Q n)] [∀ n, IsScalarTower k T (Q n)]
  (b : ∀ n, Q (n+1) →ₗ[T] Q n)

abbrev cyR (n : ℕ) := ker (tensR k R U (b n))
def bdR (n : ℕ) : Submodule R (cyR k R U b n) :=
  (range (tensR k R U (b (n+1)))).comap (cyR k R U b n).subtype
abbrev homolog (n : ℕ) := (cyR k R U b n) ⧸ bdR k R U b n

variable [IsNoetherianRing R] [IsNoetherianRing T] [Module.Finite R U]
  [∀ n : ℕ, Projective T (Q (n+1))]

theorem finiteHomology (bq : ∀ n, range (b (n+1)) = ker (b n))
    (fin : (⊤ : Submodule T (Q 0)).FG) (n : ℕ) :
    Module.Finite R (homolog k R U b n) := by
  obtain ⟨g,s,u,v,hu,hv,fu⟩ := compress b bq fin n
  haveI := isNoetherian_of_fg_of_noetherian _ (fg_tens k R U u fu)
  let Z := cyR k R U b n
  let h : Z →ₗ[R] Z :=
    ((tensR k R U u).comp Z.subtype).codRestrict Z (by
      intro x
      change tens k U (b n) (tens k U u x.val) = 0
      have hx : tens k U (b n) x.val = 0 := x.property
      rw [← comp_apply,← tens_comp,hu,tens_comp,comp_apply,hx,map_zero])
  let embed : range h →ₗ[R] range (tensR k R U u) :=
    (Z.subtype.comp (range h).subtype).codRestrict _ (by
      rintro ⟨_,x,rfl⟩
      exact ⟨x.val,rfl⟩)
  haveI : Module.Finite R (range h) := Module.Finite.of_injective embed (by
    intro x y hxy
    have hi := congrArg Subtype.val hxy
    exact Subtype.ext (Subtype.ext hi))
  apply Module.Finite.of_surjective ((bdR k R U b n).mkQ.comp (range h).subtype)
  intro z
  induction z using Submodule.Quotient.induction_on with
  | H x =>
    refine ⟨⟨h x,x,rfl⟩,?_⟩
    symm
    apply (Submodule.Quotient.eq _).mpr
    have hx : tens k U (b n) x.val = 0 := x.property
    change x.val - tens k U u x.val ∈ range (tensR k R U (b (n+1)))
    refine ⟨tens k U v x.val,?_⟩
    change tens k U (b (n+1)) (tens k U v x.val) = _
    rw [← comp_apply,← tens_comp,hv,tens_sub,tens_sub,tens_id,tens_comp]
    simp only [LinearMap.sub_apply,id_apply,comp_apply,hx,map_zero,sub_zero]

end LeanK6.ColoredSpheres.Bar

