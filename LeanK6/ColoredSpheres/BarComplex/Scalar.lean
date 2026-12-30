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

public import LeanK6.ColoredSpheres.BarComplex.Shrink

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# Finite images after balancing with a module-finite coefficient

The central ring R acts on the coefficient only, and neither need
the terms of the resolution be R-modules nor need R be a field.
-/
noncomputable section
open Module LinearMap TensorProduct
namespace LeanK6.ColoredSpheres.Bar
variable {k T R U A B : Type*} [Field k] [Ring T] [CommRing R]
  [AddCommGroup U] [Module k U] [Module R U] [Module Tᵐᵒᵖ U]
  [SMulCommClass k R U] [SMulCommClass R Tᵐᵒᵖ U]
  [AddCommGroup A] [Module k A] [Module T A]
  [AddCommGroup B] [Module k B] [Module T B]

variable (k T R U A) in
def relR : Submodule R (U ⊗[k] A) where
  carrier := bal k T U A
  zero_mem' := (bal k T U A).zero_mem
  add_mem' := (bal k T U A).add_mem
  smul_mem' r x hx := by
    change x ∈ bal k T U A at hx
    change r • x ∈ bal k T U A
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨u,t,a,rfl⟩ := h
      rw [smul_sub,smul_tmul',smul_tmul',smul_comm r]
      exact Submodule.subset_span ⟨r • u,t,a,rfl⟩
    | zero => rw [smul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [← smul_comm c r]; exact Submodule.smul_mem _ _ hx

variable (k T R U A) in
def tensModule : Module R (Tens k T U A) :=
  inferInstanceAs (Module R ((U ⊗[k] A) ⧸ relR k T R U A))

attribute [local instance low] tensModule

variable (T) in
def pair (k : Type*) [Field k] [Module k U] [Module k A] (u : U) (a : A) : Tens k T U A :=
  (bal k T U A).mkQ (u ⊗ₜ[k] a)

variable (k T) in
theorem pair_smul (r : R) (u : U) (x : A) :
    pair T k (r • u) x = r • pair T k u x := by
  change (relR k T R U A).mkQ ((r • u) ⊗ₜ[k] x) =
    r • (relR k T R U A).mkQ (u ⊗ₜ[k] x)
  rw [← smul_tmul',map_smul]

variable (k) in
theorem pair_balance (t : T) (u : U) (x : A) :
    pair T k (MulOpposite.op t • u) x = pair T k u (t • x) := by
  exact (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨u,t,x,rfl⟩)

variable (k R U) [Algebra k T] [IsScalarTower k T A] [IsScalarTower k T B]

def tensR (f : A →ₗ[T] B) : Tens k T U A →ₗ[R] Tens k T U B where
  toFun := tens k U f
  map_add' := map_add _
  map_smul' r z := by
    change tens k U f (r • z) = r • tens k U f z
    induction z using Submodule.Quotient.induction_on with
    | H z =>
      change tens k U f (r • (bal k T U A).mkQ z) = r • tens k U f ((bal k T U A).mkQ z)
      induction z using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add,smul_add,map_add,ha,hb,map_add,smul_add]
      | tmul u a =>
        change tens k U f (r • pair T k u a) = r • tens k U f (pair T k u a)
        rw [← pair_smul]
        exact (tens_pure f (r • u) a).trans ((pair_smul k T r u (f a)).trans
          (congrArg (r • ·) (tens_pure f u a).symm))

def pairs (x : A) : U →ₗ[R] Tens k T U A where
  toFun u := pair T k u x
  map_add' u v := by unfold pair;rw [add_tmul,map_add]
  map_smul' r u := pair_smul k T r u x

variable [Module.Finite R U]

theorem fg_tens (f : A →ₗ[T] B) (hf : (range f).FG) : (range (tensR k R U f)).FG := by
  obtain ⟨n,v,hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hf
  let N := ⨆ i, range (pairs (T := T) k R U (v i))
  have hn : N.FG := by
    apply Submodule.fg_iSup
    intro i
    rw [← Submodule.map_top]
    exact Module.Finite.fg_top.map _
  have hp (b : B) (hb : b ∈ range f) : ∀ u : U, pair T k u b ∈ N := by
    rw [← hv] at hb
    induction hb using Submodule.span_induction with
    | mem b h =>
      obtain ⟨i,rfl⟩ := h
      intro u
      exact (le_iSup (fun i => range (pairs (T := T) k R U (v i))) i) ⟨u,rfl⟩
    | zero => intro u;unfold pair;rw [tmul_zero,map_zero];exact N.zero_mem
    | add b c _ _ hb hc =>
      intro u
      unfold pair;rw [tmul_add,map_add]
      exact N.add_mem (hb u) (hc u)
    | smul t b _ hb => intro u;rw [← pair_balance];exact hb _
  have eq : range (tensR k R U f) = N := by
    apply le_antisymm
    · rintro _ ⟨z,rfl⟩
      induction z using Submodule.Quotient.induction_on with
      | H z =>
        change tens k U f ((bal k T U A).mkQ z) ∈ N
        induction z using TensorProduct.inductionOn with
        | add a b ha hb => rw [map_add,map_add];exact N.add_mem ha hb
        | tmul u a => rw [tens_pure];exact hp (f a) (mem_range_self f a) u
    · apply iSup_le
      intro i
      rintro _ ⟨u,rfl⟩
      have hi : v i ∈ range f := by rw [← hv];exact Submodule.subset_span (Set.mem_range_self i)
      obtain ⟨a,ha⟩ := hi
      refine ⟨pair T k u a,?_⟩
      rw [← ha]
      exact tens_pure _ _ _
  rw [eq];exact hn

end LeanK6.ColoredSpheres.Bar

