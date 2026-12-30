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

public import LeanK6.ColoredSpheres.BarComplex.Scaled

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# Scaled lifts on the global bar complexes

The relative complex is not assumed globally exact. Each homotopy step introduces one
denominator in lifting the next syzygy. For fixed degree only finitely many such steps
are needed.
-/
noncomputable section
open Module LinearMap TensorProduct
namespace LeanK6.ColoredSpheres.Bar
universe v
variable (k : Type*) {R : Type v} (B : Type v) [Field k] [CommRing R] [Ring B]
  [Algebra k R] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
  (S : Submonoid R) (t a : S)
  (ht : ∀ n (x : RelWord k R B (n+1)), relD k R B n x = 0 →
    den k B _ (t:R) x ∈ range (relD k R B (n+1)))
  (ha : ∃ g : Word k B 0 →ₗ[B ⊗[k] Bᵐᵒᵖ] RelWord k R B 0,
    (insertion k R B 0).comp g = den k B _ (a:R))

include ht ha in
theorem denLift (n : ℕ) :
    ∃ (r : S) (g : Word k B n →ₗ[B ⊗[k] Bᵐᵒᵖ] RelWord k R B n)
      (s : Word k B n →ₗ[B ⊗[k] Bᵐᵒᵖ] Word k B (n+1))
      (u : Word k B (n+1) →ₗ[B ⊗[k] Bᵐᵒᵖ] RelWord k R B (n+1))
      (v : Word k B (n+1) →ₗ[B ⊗[k] Bᵐᵒᵖ] Word k B (n+2)),
      (relD k R B n).comp u = g.comp (differential k B n) ∧
      (differential k B (n+1)).comp v = den k B _ (r:R) -
        (insertion k R B (n+1)).comp u - s.comp (differential k B n) := by
  let d := relD k R B
  let b := differential k B
  let f := insertion k R B
  have step (m : ℕ) (r : S) (g : Word k B m →ₗ[B ⊗[k] Bᵐᵒᵖ] RelWord k R B m)
      (s : Word k B m →ₗ[B ⊗[k] Bᵐᵒᵖ] Word k B (m+1))
      (l : ∀ x, g (b m x) ∈ range (d m))
      (h : ∀ x, b m (s (b m x)) = den k B _ (r:R) (b m x) - f m (g (b m x))) :
      ∃ (u : Word k B (m+1) →ₗ[B ⊗[k] Bᵐᵒᵖ] RelWord k R B (m+1))
        (v : Word k B (m+1) →ₗ[B ⊗[k] Bᵐᵒᵖ] Word k B (m+2)),
      (d m).comp u = g.comp (b m) ∧
      (b (m+1)).comp v = den k B _ (r:R) - (f (m+1)).comp u - s.comp (b m) := by
    obtain ⟨u,hu⟩ := lift_range (d m) (g.comp (b m)) l
    let w := den k B _ (r:R) - (f (m+1)).comp u - s.comp (b m)
    have hw (x : Word k B (m+1)) : w x ∈ range (b (m+1)) := by
      rw [show range (b (m+1)) = ker (b m) from exact_term k B m,mem_ker]
      have hh : b m (f (m+1) (u x)) = f m (g (b m x)) :=
        (LinearMap.congr_fun (insertion_chain k R B m) (u x)).trans
          (congrArg (f m) (LinearMap.congr_fun hu x))
      simp only [w,LinearMap.sub_apply,comp_apply,map_sub,h,hh,den_comm,sub_self]
    obtain ⟨v,hv⟩ := lift_range (b (m+1)) w hw
    exact ⟨u,v,hu,hv⟩
  induction n with
  | zero =>
    obtain ⟨g,hg⟩ := ha
    refine ⟨a,g,0,step 0 a g 0 (fun x => rel_onto k R B _) ?_⟩
    intro x
    have hx : f 0 (g (b 0 x)) = den k B _ (a:R) (b 0 x) := LinearMap.congr_fun hg _
    rw [hx,LinearMap.zero_apply,map_zero,sub_self]
  | succ n ih =>
    obtain ⟨r,g,s,u,v,hu,hv⟩ := ih
    have hb (x : Word k B (n+2)) : b n (b (n+1) x) = 0 := by
      rw [← mem_ker,← show range (b (n+1)) = ker (b n) from exact_term k B n]
      exact mem_range_self _ _
    refine ⟨t*r,(den k B _ (t:R)).comp u,(den k B _ (t:R)).comp v,
      step (n+1) (t*r) _ _ ?_ ?_⟩
    · intro x
      apply ht
      rw [← comp_apply,hu,comp_apply,hb,map_zero]
    · intro x
      have hx := LinearMap.congr_fun hv (b (n+1) x)
      change b (n+1) (v (b (n+1) x)) =
        den k B _ (r:R) (b (n+1) x) - f (n+1) (u (b (n+1) x)) - s (b n (b (n+1) x)) at hx
      rw [hb,map_zero,sub_zero] at hx
      rw [comp_apply,den_comm,hx,map_sub,comp_apply,den_comm k B (t:R) (f (n+1)),Submonoid.coe_mul,den_mul]


attribute [local instance low] coeffCommutes tensModule

include ht ha in
theorem imageWithDen (n : ℕ) :
    ∃ r : S, ∀ z : targetHH k R B n, (r:R) • z ∈ range (centralMap k R B n) := by
  obtain ⟨r,g,s,u,v,hu,hv⟩ := denLift k B S t a ht ha n
  refine ⟨r,?_⟩
  intro z
  induction z using Submodule.Quotient.induction_on with
  | H x =>
    have hx : tens k B (differential k B n) x.val = 0 := x.property
    have hy : tens k B (relD k R B n) (tens k B u x.val) = 0 := by
      rw [← comp_apply,← tens_comp,hu,tens_comp,comp_apply,hx,map_zero]
    let y : cyR k R B (relD k R B) n := ⟨tens k B u x.val,hy⟩
    refine ⟨Submodule.Quotient.mk y,?_⟩
    rw [centralMap,Submodule.mapQ_apply,← Submodule.Quotient.mk_smul]
    symm
    apply (Submodule.Quotient.eq _).mpr
    change (r:R) • x.val - tens k B (insertion k R B (n+1)) (tens k B u x.val) ∈
      range (tensR k R B (differential k B (n+1)))
    refine ⟨tens k B v x.val,?_⟩
    change tens k B (differential k B (n+1)) (tens k B v x.val) = _
    rw [← comp_apply,← tens_comp,hv,tens_sub,tens_sub,tens_comp,tens_comp]
    simp only [LinearMap.sub_apply,comp_apply,hx,map_zero,sub_zero,tens_den]

include ht ha in
theorem ontoWithDen (n : ℕ) :
    Function.Surjective (LocalizedModule.map S (centralMap k R B n)) := by
  obtain ⟨r,hr⟩ := imageWithDen k B S t a ht ha n
  intro z
  refine LocalizedModule.induction_on (fun x s => ?_) z
  obtain ⟨y,hy⟩ := hr x
  refine ⟨LocalizedModule.mk y (r*s),?_⟩
  rw [LocalizedModule.map_mk,hy,LocalizedModule.mk_eq]
  refine ⟨(1:S),?_⟩
  rw [mul_comm r s,mul_smul]
  rfl

end LeanK6.ColoredSpheres.Bar

