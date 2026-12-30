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

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# §3.4: a split map of augmented modules gives a surjection on Tor

Over the possibly noncommutative enveloping algebra T, we lift the
section and construct a chain homotopy through any required finite
degree. Only the target resolution is required to be projective.
Index 0 denotes the augmented module, index 1 the term in degree 0.
Consequently the statement at n = 3 concerns index 4. No section is
assumed on the level of chains or on the level of homology.
-/
noncomputable section
open Module LinearMap
namespace LeanK6.ColoredSpheres.Bar

variable {T : Type*} [Ring T]

theorem lift_range {P A B : Type*} [AddCommGroup P] [AddCommGroup A] [AddCommGroup B]
    [Module T P] [Module T A] [Module T B] [Projective T P]
    (d : A →ₗ[T] B) (g : P →ₗ[T] B) (hg : ∀ x, g x ∈ range d) :
    ∃ u : P →ₗ[T] A, d.comp u = g := by
  obtain ⟨u,hu⟩ := projective_lifting_property d.rangeRestrict
    (g.codRestrict _ hg) (range_eq_top.mp (range_rangeRestrict d))
  exact ⟨u,LinearMap.ext fun x => congrArg Subtype.val (LinearMap.congr_fun hu x)⟩

section Lift

variable {P Q : ℕ → Type*} [∀ n, AddCommGroup (P n)] [∀ n, Module T (P n)]
  [∀ n, AddCommGroup (Q n)] [∀ n, Module T (Q n)]
  [∀ n : ℕ, Projective T (Q (n+1))]
  (d : ∀ n, P (n+1) →ₗ[T] P n) (b : ∀ n, Q (n+1) →ₗ[T] Q n)
  (f : ∀ n, P n →ₗ[T] Q n)

/-- A segment of the homotopy right inverse in any specified degree.
The section of the augmentation is the only initial datum. -/
theorem lifted (d₀ : Function.Surjective (d 0))
    (dp : ∀ n, range (d (n+1)) = ker (d n))
    (bq : ∀ n, range (b (n+1)) = ker (b n))
    (comm : ∀ n, (b n).comp (f (n+1)) = (f n).comp (d n))
    (sec : ∃ g : Q 0 →ₗ[T] P 0, (f 0).comp g = LinearMap.id)
    (n : ℕ) :
    ∃ (g : Q n →ₗ[T] P n) (s : Q n →ₗ[T] Q (n+1))
      (u : Q (n+1) →ₗ[T] P (n+1)) (v : Q (n+1) →ₗ[T] Q (n+2)),
      (d n).comp u = g.comp (b n) ∧
      (b (n+1)).comp v = LinearMap.id - (f (n+1)).comp u - s.comp (b n) := by
  have step (m : ℕ) (g : Q m →ₗ[T] P m) (s : Q m →ₗ[T] Q (m+1))
      (l : ∀ x, g (b m x) ∈ range (d m))
      (h : ∀ x, b m (s (b m x)) = b m x - f m (g (b m x))) :
      ∃ (u : Q (m+1) →ₗ[T] P (m+1)) (v : Q (m+1) →ₗ[T] Q (m+2)),
      (d m).comp u = g.comp (b m) ∧
      (b (m+1)).comp v = LinearMap.id - (f (m+1)).comp u - s.comp (b m) := by
    obtain ⟨u,hu⟩ := lift_range (d m) (g.comp (b m)) l
    let w : Q (m+1) →ₗ[T] Q (m+1) := LinearMap.id - (f (m+1)).comp u - s.comp (b m)
    have hw (x : Q (m+1)) : w x ∈ range (b (m+1)) := by
      rw [bq,mem_ker]
      simp only [w,LinearMap.sub_apply,id_apply,comp_apply,map_sub,h]
      have hh : b m (f (m+1) (u x)) = f m (g (b m x)) :=
        (LinearMap.congr_fun (comm m) (u x)).trans (congrArg (f m) (LinearMap.congr_fun hu x))
      rw [hh,sub_self]
    obtain ⟨v,hv⟩ := lift_range (b (m+1)) w hw
    exact ⟨u,v,hu,hv⟩
  induction n with
  | zero =>
    obtain ⟨g,hg⟩ := sec
    refine ⟨g,0,step 0 g 0 (fun x => d₀ _) ?_⟩
    intro x
    have hx : f 0 (g (b 0 x)) = b 0 x := LinearMap.congr_fun hg _
    rw [hx,LinearMap.zero_apply,map_zero,sub_self]
  | succ n ih =>
    obtain ⟨g,s,u,v,hu,hv⟩ := ih
    have hb (x : Q (n+2)) : b n (b (n+1) x) = 0 := by
      rw [← mem_ker,← bq]
      exact mem_range_self _ _
    refine ⟨u,v,step (n+1) u v ?_ ?_⟩
    · intro x
      rw [dp,mem_ker,← comp_apply,hu,comp_apply,hb,map_zero]
    · intro x
      rw [← comp_apply,hv]
      simp only [LinearMap.sub_apply,id_apply,comp_apply,hb,map_zero,sub_zero]

end Lift

section Balanced
open TensorProduct
variable {k : Type*} [Field k] [Algebra k T]
  {U A B C : Type*} [AddCommGroup U] [Module k U] [Module Tᵐᵒᵖ U]
  [AddCommGroup A] [Module k A] [Module T A] [IsScalarTower k T A]
  [AddCommGroup B] [Module k B] [Module T B] [IsScalarTower k T B]
  [AddCommGroup C] [Module k C] [Module T C] [IsScalarTower k T C]

/-- Balance the ordinary tensor product over the enveloping algebra. -/
def bal (k T U A : Type*) [Field k] [Ring T] [AddCommGroup U] [Module k U]
    [Module Tᵐᵒᵖ U] [AddCommGroup A] [Module k A] [Module T A] :
    Submodule k (U ⊗[k] A) :=
  Submodule.span k {z | ∃ (u : U) (t : T) (x : A),
    (MulOpposite.op t • u) ⊗ₜ[k] x - u ⊗ₜ[k] (t • x) = z}

abbrev Tens (k T U A : Type*) [Field k] [Ring T] [AddCommGroup U] [Module k U]
    [Module Tᵐᵒᵖ U] [AddCommGroup A] [Module k A] [Module T A] :=
  (U ⊗[k] A) ⧸ bal k T U A

variable (k U) in
def tens (f : A →ₗ[T] B) : Tens k T U A →ₗ[k] Tens k T U B :=
  (bal k T U A).mapQ (bal k T U B) ((f.restrictScalars k).lTensor U) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,t,x,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap,map_sub,lTensor_tmul,lTensor_tmul,
      restrictScalars_apply,restrictScalars_apply,map_smul]
    exact Submodule.subset_span ⟨u,t,f x,rfl⟩)

theorem tens_pure (f : A →ₗ[T] B) (u : U) (a : A) :
    tens k U f ((bal k T U A).mkQ (u ⊗ₜ[k] a)) =
      (bal k T U B).mkQ (u ⊗ₜ[k] f a) := by
  unfold tens
  rw [Submodule.mkQ_apply,Submodule.mapQ_apply,lTensor_tmul]
  rfl

omit [Algebra k T] [IsScalarTower k T A] [IsScalarTower k T B] in
theorem tens_ext {f g : Tens k T U A →ₗ[k] Tens k T U B}
    (h : ∀ u a, f ((bal k T U A).mkQ (u ⊗ₜ[k] a)) =
      g ((bal k T U A).mkQ (u ⊗ₜ[k] a))) : f = g := by
  apply LinearMap.ext
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    change f ((bal k T U A).mkQ z) = g ((bal k T U A).mkQ z)
    induction z using TensorProduct.inductionOn with
    | tmul a b => exact h _ _
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

variable (k U) in
theorem tens_comp (g : B →ₗ[T] C) (f : A →ₗ[T] B) :
    tens k U (g.comp f) = (tens k U g).comp (tens k U f) := by
  apply tens_ext
  intro u a
  rw [comp_apply,tens_pure,tens_pure,tens_pure,comp_apply]

variable (k U) in
theorem tens_sub (f g : A →ₗ[T] B) :
    tens k U (f-g) = tens k U f - tens k U g := by
  apply tens_ext
  intro u a
  rw [LinearMap.sub_apply,tens_pure,tens_pure,tens_pure,LinearMap.sub_apply,TensorProduct.tmul_sub,map_sub]

variable (k U) in
theorem tens_id : tens k U (LinearMap.id : A →ₗ[T] A) = LinearMap.id := by
  apply tens_ext
  intro u a
  rw [tens_pure,id_apply,id_apply]

end Balanced

section Cycles
variable (k U : Type*) [Field k] [Algebra k T] [AddCommGroup U]
  [Module k U] [Module Tᵐᵒᵖ U]
  {P Q : ℕ → Type*} [∀ n, AddCommGroup (P n)] [∀ n, Module T (P n)]
  [∀ n, AddCommGroup (Q n)] [∀ n, Module T (Q n)]
  [∀ n, Module k (P n)] [∀ n, Module k (Q n)]
  [∀ n, IsScalarTower k T (P n)] [∀ n, IsScalarTower k T (Q n)]
  [∀ n : ℕ, Projective T (Q (n+1))]
  (d : ∀ n, P (n+1) →ₗ[T] P n) (b : ∀ n, Q (n+1) →ₗ[T] Q n)
  (f : ∀ n, P n →ₗ[T] Q n)
  (d₀ : Function.Surjective (d 0))
  (dp : ∀ n, range (d (n+1)) = ker (d n))
  (bq : ∀ n, range (b (n+1)) = ker (b n))
  (comm : ∀ n, (b n).comp (f (n+1)) = (f n).comp (d n))
  (sec : ∃ g : Q 0 →ₗ[T] P 0, (f 0).comp g = LinearMap.id)

include d₀ dp bq comm sec in
/-- In each positive homological degree (n ≥ 1), the map after
tensoring lifts every cycle up to a boundary. No flatness of the
coefficient module U is needed. -/
theorem cycleLift (n : ℕ) {x : Tens k T U (Q (n+1))} (hx : tens k U (b n) x = 0) :
    ∃ y : Tens k T U (P (n+1)), tens k U (d n) y = 0 ∧
      x - tens k U (f (n+1)) y ∈ range (tens k U (b (n+1))) := by
  obtain ⟨g,s,u,v,hu,hv⟩ := lifted d b f d₀ dp bq comm sec n
  refine ⟨tens k U u x, ?_, tens k U v x, ?_⟩
  · rw [← comp_apply,← tens_comp,hu,tens_comp,comp_apply,hx,map_zero]
  · rw [← comp_apply,← tens_comp,hv,tens_sub,tens_sub,tens_id,tens_comp,tens_comp]
    simp only [LinearMap.sub_apply,id_apply,comp_apply,hx,map_zero,sub_zero]

include d₀ dp bq comm sec in
/-- Specialization to the comparison needed for localized third
homology. The two class maps identify these resolutions with the
chosen complexes. Only target classes need representatives. -/
theorem thirdSurjective {M N : Type*} (L : M → N)
    (src : ker (tens k U (d 3)) → M)
    (tgt : ker (tens k U (b 3)) → N)
    (onto : Function.Surjective tgt)
    (boundary : ∀ x y : ker (tens k U (b 3)),
      (x.val - y.val) ∈ range (tens k U (b 4)) → tgt x = tgt y)
    (compare : ∀ y : ker (tens k U (d 3)), ∀ hy : tens k U (f 4) y.val ∈ ker (tens k U (b 3)),
      L (src y) = tgt ⟨tens k U (f 4) y.val,hy⟩) :
    Function.Surjective L := by
  intro z
  obtain ⟨x,rfl⟩ := onto z
  obtain ⟨y,hy,hxy⟩ := cycleLift k U d b f d₀ dp bq comm sec 3 (x := x.val) x.property
  have hc : tens k U (f 4) y ∈ ker (tens k U (b 3)) := by
    rw [mem_ker,← comp_apply,← tens_comp,comm 3,tens_comp,comp_apply,hy,map_zero]
  exact ⟨src ⟨y,hy⟩,(compare ⟨y,hy⟩ hc).trans (boundary x _ hxy).symm⟩

end Cycles
end LeanK6.ColoredSpheres.Bar

