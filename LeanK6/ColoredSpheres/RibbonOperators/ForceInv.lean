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

public import LeanK6.ColoredSpheres.RibbonOperators.TailQuotient
public import LeanK6.ColoredSpheres.RibbonOperators.SplitInvariant

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # A simple equivariant tail has a positive-degree invariant -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
namespace Tails
open LeanK6.PeriodMaps.InvariantIntegral
variable {A : Type*} [Ring A] [Algebra k A]

variable {ρ : J →ₐ[k] Module.End k A} {δ : A →ₐ[k] A} {W : Submodule k A}
variable {T : Crossing k J}

/-- An infinite-dimensional graded algebra whose nonzero graded ideals contain
a tail has an invariant of positive degree. The quotient of a tail by the image
of T - id is a nonzero finite-dimensional algebra with surjective product. Its
invariant is lifted to the tail by exactness of invariants. -/
theorem invariant [IsSemisimpleRing J] [Module.Finite k J] [CharZero k] [IsAlgClosed k]
    [Nontrivial A]
    (G : Generated ρ δ W) (hn : NoTail W ⊥) (hp : SimpleTail ρ δ W)
    (hb : Channel.Braided ρ T) (hs : Function.Involutive (antipode k (A:=J))) :
    ∃ n : ℕ, 0 < n ∧ ∃ x ∈ W ^ n, x ≠ 0 ∧ ∀ g, ρ g x = counit (R:=k) g • x := by
  obtain ⟨M,a,f,ha,F₀⟩ := shift_exists G hn hp hb hs
  let N := M+1
  have F : Shift ρ W N a f := F₀.restrict (Nat.le_succ M)
  letI : NonUnitalRing (Wrapped W N f) := F.wrapped G hb
  letI : IsScalarTower k (Wrapped W N f) (Wrapped W N f) :=
    ⟨fun c x y => (F.wrappedMul G hb).map_smul₂ c x y⟩
  letI : SMulCommClass k (Wrapped W N f) (Wrapped W N f) :=
    ⟨fun c x y => ((F.wrappedMul G hb x).map_smul c y).symm⟩
  haveI : Module.Finite k (Wrapped W N f) := F.wrapped_finite G ha
  haveI : Nontrivial (Wrapped W N f) := F.wrapped_nontrivial G ha hn
  obtain ⟨σ,H⟩ := F.wrapped_action G
  have mul (g : J) (x y : Wrapped W N f) : σ g (x*y) =
      ∑ j ∈ (ℛ k g).index, σ ((ℛ k g).left j) x * σ ((ℛ k g).right j) y := by
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨y,rfl⟩ := Submodule.mkQ_surjective _ y
    have hm (x y : upper W N) : (differences W N f).mkQ x * (differences W N f).mkQ y =
      (differences W N f).mkQ ⟨x.val*y.val,upper_mul x.property y.property⟩ := rfl
    simp only [hm,H,← map_sum]
    refine congrArg (differences W N f).mkQ (Subtype.ext ?_)
    rw [Submodule.coe_sum]
    exact G.compat g x.val y.val
  have onto : Function.Surjective (LinearMap.mul' k (Wrapped W N f)) := by
    have h : LinearMap.mul' k (Wrapped W N f) = TensorProduct.lift (F.wrappedMul G hb) :=
      TensorProduct.ext' fun _ _ => rfl
    rw [h]
    exact LinearMap.range_eq_top.mp (F.wrapped_onto G hb ha)
  obtain ⟨y,hy,hinv⟩ := Channel.invariant_of_surjective_mul σ hs mul onto
  obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective _ y
  -- lift the invariant to the tail, and take a homogeneous component
  obtain ⟨e,he,hi⟩ := normalized_integral k J
  have fixed (g : J) (z : A) : ρ g (ρ e z) = counit (R:=k) g • ρ e z := by
    rw [← mul_apply_eq_comp,← map_mul,hi,map_smul]; rfl
  have hz : ρ e x.val ≠ 0 := by
    intro h
    apply hy
    have h' := hinv e
    rw [he,one_smul,H] at h'
    rw [← h']
    exact (congrArg (differences W N f).mkQ (Subtype.ext h)).trans (map_zero _)
  obtain ⟨c,hc,hc',hc0,-,hall⟩ := components G
  obtain ⟨n,hn'⟩ : ∃ n, c n (ρ e x.val) ≠ 0 := by
    by_contra! h
    exact hz (hall _ h)
  refine ⟨n,Nat.pos_of_ne_zero ?_,_,hc n _,hn',fun g => ?_⟩
  · rintro rfl
    apply hn'
    exact upper_eq (u:=c 0) (v:=0) (fun m hm z hz => hc0 _ _ (by omega) z hz)
      (upper_stable G N e _ x.property)
  · have comm : c n (ρ g (ρ e x.val)) = ρ g (c n (ρ e x.val)) := by
      refine upper_eq (N:=N) (u:=(c n).comp (ρ g)) (v:=(ρ g).comp (c n))
        (fun m _ z hz => ?_) (upper_stable G N e _ x.property)
      change c n (ρ g z) = ρ g (c n z)
      by_cases h : n = m
      · subst m
        rw [hc' _ z hz,hc' _ _ (G.pow n g z hz)]
      · rw [hc0 _ _ h z hz,hc0 _ _ h _ (G.pow m g z hz),map_zero]
    rw [← comm,fixed,map_smul]

end Tails
end LeanK6.ColoredSpheres.Braid
