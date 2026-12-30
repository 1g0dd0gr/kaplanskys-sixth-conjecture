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

public import LeanK6.ColoredSpheres.InvariantHomology.Balance

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology.Outside
open Module LinearMap TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
universe u v

section Comparison
variable {T : Type*} [Ring T]
  {P Q Z : ℕ → Type*} [∀ n, AddCommGroup (P n)] [∀ n, Module T (P n)]
  [∀ n, AddCommGroup (Q n)] [∀ n, Module T (Q n)]
  [∀ n, AddCommGroup (Z n)] [∀ n, Module T (Z n)]
  [∀ n : ℕ, Projective T (Q (n+1))]
  (d : ∀ n, P (n+1) →ₗ[T] P n) (b : ∀ n, Q (n+1) →ₗ[T] Q n)
  (c : ∀ n, Z (n+1) →ₗ[T] Z n) (f : ∀ n, P n →ₗ[T] Z n)
  (j : ∀ n, Q n →ₗ[T] Z n)
  (d₀ : Function.Surjective (d 0))
  (dp : ∀ n, range (d (n+1)) = ker (d n))
  (bq : ∀ n, range (b (n+1)) = ker (b n))
  (cz : ∀ n, range (c (n+1)) = ker (c n))
  (comm : ∀ n, (c n).comp (f (n+1)) = (f n).comp (d n))
  (nat : ∀ n, (c n).comp (j (n+1)) = (j n).comp (b n))
  (sec : ∃ g : Q 0 →ₗ[T] P 0, (f 0).comp g = j 0)

include d₀ dp bq cz comm nat sec in
/-- Lift the section of the multiplication through a chosen degree. The
projective source Q is the global bar resolution and both P and Z are
already localized. Thus all maps can be taken over the original enveloping
algebra, by the adjunction of extension and restriction of scalars. -/
theorem lift_local (n : ℕ) :
    ∃ (g : Q n →ₗ[T] P n) (s : Q n →ₗ[T] Z (n+1))
      (u : Q (n+1) →ₗ[T] P (n+1)) (v : Q (n+1) →ₗ[T] Z (n+2)),
      (d n).comp u = g.comp (b n) ∧
      (c (n+1)).comp v = j (n+1) - (f (n+1)).comp u - s.comp (b n) := by
  have step (m : ℕ) (g : Q m →ₗ[T] P m) (s : Q m →ₗ[T] Z (m+1))
      (l : ∀ x, g (b m x) ∈ range (d m))
      (h : ∀ x, c m (s (b m x)) = j m (b m x) - f m (g (b m x))) :
      ∃ (u : Q (m+1) →ₗ[T] P (m+1)) (v : Q (m+1) →ₗ[T] Z (m+2)),
      (d m).comp u = g.comp (b m) ∧
      (c (m+1)).comp v = j (m+1) - (f (m+1)).comp u - s.comp (b m) := by
    obtain ⟨u,hu⟩ := lift_range (d m) (g.comp (b m)) l
    let w : Q (m+1) →ₗ[T] Z (m+1) := j (m+1) - (f (m+1)).comp u - s.comp (b m)
    have hw (x : Q (m+1)) : w x ∈ range (c (m+1)) := by
      rw [cz,mem_ker]
      have hj : c m (j (m+1) x) = j m (b m x) := LinearMap.congr_fun (nat m) x
      have hh : c m (f (m+1) (u x)) = f m (g (b m x)) :=
        (LinearMap.congr_fun (comm m) (u x)).trans (congrArg (f m) (LinearMap.congr_fun hu x))
      simp only [w,LinearMap.sub_apply,comp_apply,map_sub,h,hj,hh,sub_self]
    obtain ⟨v,hv⟩ := lift_range (c (m+1)) w hw
    exact ⟨u,v,hu,hv⟩
  induction n with
  | zero =>
    obtain ⟨g,hg⟩ := sec
    refine ⟨g,0,step 0 g 0 (fun x => d₀ _) ?_⟩
    intro x
    have hx : f 0 (g (b 0 x)) = j 0 (b 0 x) := LinearMap.congr_fun hg _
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
      simp only [LinearMap.sub_apply,comp_apply,hb,map_zero,sub_zero]

variable (k U : Type*) [Field k] [Algebra k T] [AddCommGroup U]
  [Module k U] [Module Tᵐᵒᵖ U]
  [∀ n, Module k (P n)] [∀ n, Module k (Q n)] [∀ n, Module k (Z n)]
  [∀ n, IsScalarTower k T (P n)] [∀ n, IsScalarTower k T (Q n)] [∀ n, IsScalarTower k T (Z n)]

include d₀ dp bq cz comm nat sec in
theorem tensor_lift (n : ℕ) {x : Tens k T U (Q (n+1))} (hx : tens k U (b n) x = 0) :
    ∃ y : Tens k T U (P (n+1)), tens k U (d n) y = 0 ∧
      tens k U (j (n+1)) x - tens k U (f (n+1)) y ∈ range (tens k U (c (n+1))) := by
  obtain ⟨g,s,u,v,hu,hv⟩ := lift_local d b c f j d₀ dp bq cz comm nat sec n
  refine ⟨tens k U u x, ?_, tens k U v x, ?_⟩
  · rw [← comp_apply,← tens_comp,hu,tens_comp,comp_apply,hx,map_zero]
  · rw [← comp_apply,← tens_comp,hv,tens_sub,tens_sub,tens_comp,tens_comp]
    simp only [LinearMap.sub_apply,comp_apply,hx,map_zero,sub_zero]

end Comparison

variable (k : Type u) {R : Type v} [Field k] [CommRing R] [Algebra k R]
  (S : Submonoid R) (B : Type v) [Ring B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
  {X Y Z : Type v}
  [AddCommGroup X] [Module (B ⊗[k] Bᵐᵒᵖ) X]
  [AddCommGroup Y] [Module (B ⊗[k] Bᵐᵒᵖ) Y]
  [AddCommGroup Z] [Module (B ⊗[k] Bᵐᵒᵖ) Z]
local notation "T" => B ⊗[k] Bᵐᵒᵖ

/-- A complex exact after inverting a denominator becomes exact as a
complex of modules over the two localized outer actions. -/
theorem exact_loc (f : X →ₗ[T] Y) (g : Y →ₗ[T] Z)
    (hfg : ∀ x, g (f x) = 0)
    (h : ∀ y, g y = 0 → ∃ s : both k S, act k S B s y ∈ range f) :
    range (loc k S B f) = ker (loc k S B g) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    induction x using casesFrac k S B with
    | h x p => rw [mem_ker,loc_frac,loc_frac,hfg,zero_frac]
  · intro y
    induction y using casesFrac k S B with
    | h y p =>
      intro hy
      rw [mem_ker,loc_frac,frac_zero] at hy
      obtain ⟨q,hq⟩ := hy
      have he : g (act k S B q y) = 0 := (map_smul g _ _).trans hq
      obtain ⟨a,x,hx⟩ := h _ he
      refine ⟨frac k S B x (a*(q*p)),?_⟩
      rw [loc_frac,hx,frac_cancel,frac_cancel]

theorem loc_onto (f : X →ₗ[T] Y) (hf : Function.Surjective f) :
    Function.Surjective (loc k S B f) := by
  intro y
  induction y using casesFrac k S B with
  | h y p =>
    obtain ⟨x,rfl⟩ := hf y
    exact ⟨frac k S B x p,loc_frac k S B f x p⟩

theorem abs_exact (n : ℕ) :
    range (loc k S B (differential k B (n+1))) = ker (loc k S B (differential k B n)) := by
  refine exact_loc k S B _ _ (double_zero n) ?_
  intro y hy
  refine ⟨1,?_⟩
  rw [exact_term,mem_ker]
  unfold act
  rw [map_smul,hy,smul_zero]

theorem insert_loc (n : ℕ) :
    (loc k S B (differential k B n)).comp (loc k S B (insertion k R B (n+1))) =
    (loc k S B (insertion k R B n)).comp (loc k S B (relD k R B n)) := by
  apply LinearMap.ext
  intro z
  induction z using casesFrac k S B with
  | h x p =>
    simp only [comp_apply,loc_frac]
    exact congrArg (fun y => frac k S B y p) (LinearMap.congr_fun (insertion_chain k R B n) x)

theorem unit_loc (n : ℕ) :
    (loc k S B (differential k B n)).comp (atDen k S B _ 1) =
    (atDen k S B _ 1).comp (differential k B n) :=
  LinearMap.ext fun x => loc_frac k S B _ x 1

end Divisibility.InvariantHomology.Outside
