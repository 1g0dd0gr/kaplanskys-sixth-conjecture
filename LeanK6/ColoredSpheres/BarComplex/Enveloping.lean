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

public import LeanK6.ColoredSpheres.BarComplex.Finite

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# Noetherianity of the enveloping algebra in §3.4

For a noncommutative algebra B finite over a central, affine commutative
k-algebra R, the tensor product B ⊗ₖ Bᵒᵖ is left Noetherian.
-/
noncomputable section
open Module LinearMap TensorProduct
namespace LeanK6.ColoredSpheres.Bar

variable (k R B : Type*) [Field k] [CommRing R] [Ring B] [Algebra k R] [Algebra k B]
  [Algebra R B] [IsScalarTower k R B] [Algebra.FiniteType k R] [Module.Finite R B]

theorem centralNoetherian : IsNoetherianRing (R ⊗[k] R) := by
  haveI := Algebra.FiniteType.isNoetherianRing k R
  haveI : Algebra.FiniteType R (R ⊗[k] R) := by
    obtain ⟨S,hs,gen⟩ := Subalgebra.fg_def.mp (Algebra.FiniteType.out (R := k) (A := R))
    let i : R →ₐ[k] R ⊗[k] R := Algebra.TensorProduct.includeRight
    let A := Algebra.adjoin R (i '' S)
    have right (r : R) : i r ∈ A := by
      have hr : r ∈ Algebra.adjoin k S := by rw [gen];exact trivial
      induction hr using Algebra.adjoin_induction with
      | mem x h => exact Algebra.subset_adjoin (Set.mem_image_of_mem i h)
      | algebraMap c =>
        rw [AlgHom.commutes,IsScalarTower.algebraMap_apply k R (R ⊗[k] R)]
        exact A.algebraMap_mem _
      | add x y _ _ hx hy => rw [map_add];exact A.add_mem hx hy
      | mul x y _ _ hx hy => rw [map_mul];exact A.mul_mem hx hy
    constructor
    apply Subalgebra.fg_def.mpr
    refine ⟨i '' S,hs.image _,top_unique ?_⟩
    intro z hz;clear hz
    change z ∈ A
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => exact A.add_mem hx hy
    | tmul r s =>
      have h := A.smul_mem (right s) r
      change r • ((1:R) ⊗ₜ[k] s) ∈ A at h
      rw [smul_tmul',smul_eq_mul,mul_one] at h
      exact h
  exact Algebra.FiniteType.isNoetherianRing R _

include R in
theorem envNoetherian : IsNoetherianRing (B ⊗[k] Bᵐᵒᵖ) := by
  haveI := centralNoetherian k R
  let i : R ⊗[k] R →ₐ[k] B ⊗[k] Bᵐᵒᵖ := Algebra.TensorProduct.map
    (IsScalarTower.toAlgHom k R B) (IsScalarTower.toAlgHom k R Bᵐᵒᵖ)
  letI : Module (R ⊗[k] R) (B ⊗[k] Bᵐᵒᵖ) := Module.compHom _ i.toRingHom
  haveI : IsScalarTower (R ⊗[k] R) (B ⊗[k] Bᵐᵒᵖ) (B ⊗[k] Bᵐᵒᵖ) :=
    ⟨fun x y z => mul_assoc (i x) y z⟩
  have act (r s : R) (b : B) (c : Bᵐᵒᵖ) :
      (r ⊗ₜ[k] s) • (b ⊗ₜ[k] c) = (r • b) ⊗ₜ[k] (s • c) := by
    change i (r ⊗ₜ[k] s) * (b ⊗ₜ[k] c) = _
    unfold i
    rw [Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.tmul_mul_tmul,Algebra.smul_def,Algebra.smul_def]
    rfl
  haveI : Module.Finite (R ⊗[k] R) (B ⊗[k] Bᵐᵒᵖ) := by
    obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R := R) (M := B)
    obtain ⟨m,w,hw⟩ := Module.Finite.exists_fin (R := R) (M := Bᵐᵒᵖ)
    let f : Fin n × Fin m → B ⊗[k] Bᵐᵒᵖ := fun p => v p.1 ⊗ₜ[k] w p.2
    let W := Submodule.span (R ⊗[k] R) (Set.range f)
    constructor
    have h : W = ⊤ := by
      apply top_unique
      intro z hz;clear hz
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => exact W.add_mem hx hy
      | tmul b c =>
        have hb : b ∈ Submodule.span R (Set.range v) := by rw [hv];exact trivial
        have hc : c ∈ Submodule.span R (Set.range w) := by rw [hw];exact trivial
        induction hb, hc using Submodule.span_induction₂ with
        | mem_mem x y hx hy =>
          obtain ⟨a,rfl⟩ := hx
          obtain ⟨b,rfl⟩ := hy
          exact Submodule.subset_span (Set.mem_range_self (a,b))
        | zero_left => rw [zero_tmul];exact W.zero_mem
        | zero_right => rw [tmul_zero];exact W.zero_mem
        | add_left _ _ _ _ _ _ hx hy => rw [add_tmul];exact W.add_mem hx hy
        | add_right _ _ _ _ _ _ hx hy => rw [tmul_add];exact W.add_mem hx hy
        | smul_left r b c _ _ hbc =>
          have h := W.smul_mem (r ⊗ₜ[k] (1:R)) hbc
          rw [act,one_smul] at h
          exact h
        | smul_right s b c _ _ hbc =>
          have h := W.smul_mem ((1:R) ⊗ₜ[k] s) hbc
          rw [act,one_smul] at h
          exact h
    rw [← h]
    exact Submodule.fg_span (Set.finite_range f)
  exact IsNoetherianRing.of_finite (R ⊗[k] R) _


omit [Algebra.FiniteType k R] [Module.Finite R B] [IsScalarTower k R B] [Algebra k R] in
theorem coeffCommutes : SMulCommClass R (B ⊗[k] Bᵐᵒᵖ)ᵐᵒᵖ B := by
  constructor
  intro r t u
  rw [← MulOpposite.op_unop t]
  generalize t.unop = t'
  induction t' using TensorProduct.inductionOn with
    | add x y hx hy => rw [MulOpposite.op_add,add_smul,smul_add,hx,hy,add_smul]
    | tmul a b =>
      rw [← MulOpposite.op_unop b,coeff_act,coeff_act,← mul_smul_comm,smul_mul_assoc]

omit [Algebra.FiniteType k R] [Module.Finite R B] [IsScalarTower k R B] in
theorem augFG : (⊤ : Submodule (B ⊗[k] Bᵐᵒᵖ) (Word k B 0)).FG := by
  apply Submodule.fg_iff_exists_fin_generating_family.mpr
  let x : Word k B 0 := (1:B)
  refine ⟨1,fun _ => x,top_unique ?_⟩
  intro z _
  let z' : B := z
  have he : (z' ⊗ₜ[k] MulOpposite.op (1:B)) • x = z := by
    have h := (regular k B).act z' (MulOpposite.op (1:B)) (1:B)
    refine h.trans ?_
    change z' * (1 * 1) = z'
    rw [one_mul,mul_one]
  rw [← he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (0:Fin 1)))


attribute [local instance low] coeffCommutes tensModule

/-- HH_n(B,B) as a module over R; n ≥ 1 is unaugmented. -/
abbrev targetHH (n : ℕ) := homolog k R B (differential k B) n

theorem targetHH_finite (n : ℕ) : Module.Finite R (targetHH k R B n) := by
  haveI := Algebra.FiniteType.isNoetherianRing k R
  haveI := envNoetherian k R B
  exact finiteHomology k R B _ (exact_term k B) (augFG k B) n

end LeanK6.ColoredSpheres.Bar

