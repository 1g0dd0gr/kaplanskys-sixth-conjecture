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

public import LeanK6.ColoredSpheres.InvariantHomology.Augment
public import LeanK6.ColoredSpheres.InvariantHomology.Invariants

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal LeanK6.TraceBounds.AntipodeTrace
open LeanK6.ColoredSpheres.Braid.Tails

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  [CharZero k] [IsAlgClosed k] [IsSemisimpleRing J] [Module.Finite k J]

section Unitization
open LeanK6.ColoredSpheres.Braid.Channel

variable {A : Type*} [NonUnitalRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]

/-- Existence of a nonzero invariant in a finite-dimensional nonunital
algebra with surjective product (Lemma 3.2 (2)). -/
theorem lemma_3_2_2 [Module.Finite k A] [Nontrivial A]
    (ρ : J →ₐ[k] Module.End k A)
    (hm : ∀ (h : J) (x y : A), ρ h (x * y) =
      ∑ i ∈ (ℛ k h).index, ρ ((ℛ k h).left i) x * ρ ((ℛ k h).right i) y)
    (hp : Function.Surjective (LinearMap.mul' k A)) :
    ∃ y : A, y ≠ 0 ∧ ∀ h : J, ρ h y = counit (R := k) h • y := by
  have : Module.Finite k (Unitization k A) :=
    Module.Finite.of_surjective (Unitization.linearEquiv k k A).symm.toLinearMap
      (Unitization.linearEquiv k k A).symm.surjective
  let N := Ring.jacobson (Unitization k A)
  let q := Ideal.Quotient.mkₐ k N
  have hq : Function.Surjective q := Ideal.Quotient.mkₐ_surjective k _
  have h0 (x : Unitization k A) : q x = 0 ↔ x ∈ N := Ideal.Quotient.eq_zero_iff_mem
  have : Module.Finite k (Unitization k A ⧸ N) := Module.Finite.of_surjective q.toLinearMap hq
  have : IsArtinianRing (Unitization k A) := IsArtinianRing.of_finite k _
  have : IsSemisimpleRing (Unitization k A ⧸ N) := IsSemiprimaryRing.isSemisimpleRing
  have hc := onUnit_compat ρ hm
  obtain ⟨σ,H⟩ := induced (onUnit ρ) q hq fun g x hx =>
    (h0 _).mpr (LeanK6.Statements.lemma_3_2_1 (onUnit ρ) hc g ((h0 x).mp hx))
  have eq (g : J) (x : A) : σ g (q x) = q (ρ g x : A) := by
    rw [← onUnit_inr]
    exact (H g _).symm
  -- the augmentation ideal of the semisimple quotient
  let ε := Ideal.Quotient.liftₐ N (Unitization.fstHom k A) (radical_in_augmentation k)
  have he (h : J) (x : Unitization k A ⧸ N) : ε (σ h x) = counit (R:=k) h • ε x := by
    obtain ⟨u,rfl⟩ := hq x
    have eq : q (onUnit ρ h u) = σ h (q u) := H h u
    rw [← eq]
    rfl
  have h1 (h : J) : σ h 1 = counit (R := k) h • 1 := by
    have h := H h 1
    change q (onUnit ρ _ 1) = σ _ (q 1) at h
    rw [onUnit_one,map_smul,map_one] at h
    exact h.symm
  obtain ⟨p,hpI,hpid,hpr,hpe⟩ :=
    augmentation_projection σ (induced_mul σ (onUnit ρ) q hq H hc) h1 antipode_involutive ε he
  -- the value of the projection at the unit
  obtain ⟨u,hu⟩ := hq (p 1)
  have hfst : u.fst = 0 := by
    change ε (q u) = 0
    rw [hu,hpI]
  let a := u.snd
  have ha : q (a : Unitization k A) = p 1 := by
    have hua : u = (a : Unitization k A) := Unitization.ext hfst rfl
    rw [← hua,hu]
  have hinv (h : J) : σ h (p 1) = counit (R := k) h • p 1 := by
    rw [← hpe,h1,map_smul]
  have hne : p 1 ≠ 0 := by
    intro h
    obtain ⟨x,hx⟩ := image_ne_zero k hp
    apply hx
    rw [← h0,← hpid (q (x : Unitization k A)) rfl,
      ← one_mul (q (x : Unitization k A)),hpr,h,zero_mul]
  -- exactness of invariants
  obtain ⟨e,he,hi⟩ := normalized_integral k J
  refine ⟨ρ e a,fun hz => hne ?_,fun h => ?_⟩
  · have h := eq e a
    rw [ha,hinv,he,one_smul,hz,Unitization.inr_zero,map_zero] at h
    exact h
  · rw [← mul_apply_eq_comp,← map_mul,hi,map_smul]
    rfl

end Unitization

variable {A : Type*} [Ring A] [Algebra k A]
  {ρ : J →ₐ[k] Module.End k A} {δ : A →ₐ[k] A} {W U : Submodule k A}
  {T : Crossing k J}

omit [IsAlgClosed k] in
/-- Compare the two faithful coordinate projections of the minimal relation. -/
theorem tail_shift [Nontrivial A]
    (G : Generated ρ δ W) (hn : NoTail W ⊥) (hp : SimpleTail ρ δ W)
    (hb : Channel.Braided ρ T) (hs : Function.Involutive (antipode k (A:=J))) :
    ∃ (N a : ℕ) (f : Module.End k A), 0 < a ∧ Shift ρ W N a f := by
  obtain ⟨l,x,d,s,hx,H,i,hi,j,hj,hlt⟩ := minimal_pair G hn hp hb hs
  obtain ⟨r,hr,hr'⟩ := H.section_exists hi
  let f := (LinearMap.proj j).comp r
  have f_eq (b : Fin l → A) (h : b ∈ relations ρ x s) : f (b i) = b j := by
    change (r (b i)) j = _
    rw [hr' b h]
  have hgi := good_image G hs hx s i
  have hgj := good_image G hs hx s j
  obtain ⟨u,hu⟩ := hp _ hgi (H.nonzero hi)
  obtain ⟨v,hv⟩ := hp _ hgj (H.nonzero hj)
  refine ⟨u+v,d i-d j,f,by omega,?_⟩
  constructor
  · intro n hn' z hz
    obtain ⟨b,hb',e⟩ := hgi.tail hu n (by omega) hz
    change b i = z at e
    subst z
    rw [f_eq b hb']
    exact H.homogeneous G hx hi hb' hz j _ (by omega)
  · intro n hn' z hz
    obtain ⟨b,hb',e⟩ := hgj.tail hv (n+(d i-d j)) (by omega) hz
    change b j = z at e
    subst z
    exact ⟨b i,H.homogeneous G hx hj hb' hz i n (by omega),f_eq b hb'⟩
  · intro n hn' z hz h₀
    obtain ⟨b,hb',e⟩ := hgi.tail hu n (by omega) hz
    change b i = z at e
    subst z
    rw [f_eq b hb'] at h₀
    rw [H.2 j hj b hb' h₀]; rfl
  · intro n hn' z hz g
    obtain ⟨b,hb',e⟩ := hgi.tail hu n (by omega) hz
    change b i = z at e
    subst z
    rw [f_eq b hb']
    exact f_eq _ (rel_hopf G.compat hs hb' g)
  · intro n hn' z hz y
    obtain ⟨b,hb',e⟩ := hgi.tail hu n (by omega) hz
    change b i = z at e
    subst z
    rw [f_eq b hb']
    exact f_eq _ (rel_right hb' y)

/-- An infinite-dimensional graded algebra whose nonzero graded ideals contain
a tail has an invariant of positive degree. The quotient of a tail by the image
of T - id is a nonzero finite-dimensional algebra with surjective product. Its
invariant corresponds to a sum of homogeneous components of one period. -/
theorem positive_invariant
    [Nontrivial A]
    (G : Generated ρ δ W) (hn : NoTail W ⊥) (hp : SimpleTail ρ δ W)
    (hb : Channel.Braided ρ T) (hs : Function.Involutive (antipode k (A:=J))) :
    ∃ n : ℕ, 0 < n ∧ ∃ x ∈ W ^ n, x ≠ 0 ∧ ∀ g, ρ g x = counit (R:=k) g • x := by
  obtain ⟨M,a,f,ha,F₀⟩ := tail_shift G hn hp hb hs
  let N := M+1
  have F : Shift ρ W N a f := F₀.restrict (Nat.le_succ M)
  let : NonUnitalRing (Wrapped W N f) := F.wrapped G hb
  let : IsScalarTower k (Wrapped W N f) (Wrapped W N f) :=
    ⟨fun c x y => (F.wrappedMul G hb).map_smul₂ c x y⟩
  let : SMulCommClass k (Wrapped W N f) (Wrapped W N f) :=
    ⟨fun c x y => ((F.wrappedMul G hb x).map_smul c y).symm⟩
  have : Module.Finite k (Wrapped W N f) := period_finite F G ha
  have : Nontrivial (Wrapped W N f) := period_nontrivial F G ha hn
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
  obtain ⟨y,hy,hinv⟩ := lemma_3_2_2 σ mul onto
  -- recover the invariant of a single period, then take a homogeneous component
  obtain ⟨z,hz,hne,hfixed⟩ := period_invariant F G ha H hy hinv
  obtain ⟨c,hc,hc',hc0,-,hall⟩ := components G
  obtain ⟨n,hn'⟩ : ∃ n, c n z ≠ 0 := by
    by_contra! h
    exact hne (hall _ h)
  refine ⟨n,Nat.pos_of_ne_zero ?_,_,hc n _,hn',fun g => ?_⟩
  · rintro rfl
    apply hn'
    exact upper_eq (u:=c 0) (v:=0) (fun m hm z hz => hc0 _ _ (by omega) z hz)
      hz
  · have comm : c n (ρ g z) = ρ g (c n z) := by
      refine upper_eq (N:=N) (u:=(c n).comp (ρ g)) (v:=(ρ g).comp (c n))
        (fun m _ z hz => ?_) hz
      change c n (ρ g z) = ρ g (c n z)
      by_cases h : n = m
      · subst m
        rw [hc' _ z hz,hc' _ _ (G.pow n g z hz)]
      · rw [hc0 _ _ h z hz,hc0 _ _ h _ (G.pow m g z hz),map_zero]
    rw [← comm,hfixed,map_smul]

/-- The maximal infinite quotient has a positive-degree invariant. Lift
it by the integral, preserving both its degree and its nonzero image. -/
theorem invariant_above
    (G : Generated ρ δ W) (hb : Channel.Braided ρ T)
    (hs : Function.Involutive (antipode k (A:=J))) (H : MaximalAvoid ρ δ W U) :
    ∃ n : ℕ, 0 < n ∧ ∃ x ∈ W ^ n, x ∉ U ∧ x ∈ RibbonOperators.invSpace ρ := by
  let I := idealOf H.toGood hb
  let F := A ⧸ I
  let q := Ideal.Quotient.mkₐ k I
  have hk (x : A) : q x = 0 ↔ x ∈ U := Ideal.Quotient.eq_zero_iff_mem
  have hq : Function.Surjective q := Ideal.Quotient.mkₐ_surjective k _
  have : Nontrivial (A ⧸ I) := by
    obtain ⟨x,hx,h⟩ := Set.not_subset.mp (show ¬ (↑(W ^ 1 : Submodule k A) : Set A) ⊆ U
      from H.avoid 1)
    exact ⟨q x,0,fun e => h ((hk x).mp e)⟩
  obtain ⟨σ,he⟩ := Channel.induced ρ q hq
    (fun g x h => (hk _).mpr (H.stable _ _ ((hk x).mp h)))
  let τ := Ideal.Quotient.liftₐ I (q.comp δ) (fun x hx => (hk _).mpr (H.scale _ hx))
  have hd (x : A) : q (δ x) = τ (q x) := rfl
  have G' := generated_map q hq he hd G
  have hn := avoid_map q hq W H.avoid hk
  have hp := simple_map q hq he hd H hk
  have hb' := Channel.induced_braided _ _ _ q hq he hb
  obtain ⟨n,hpos,y,hy,hne,hy'⟩ := positive_invariant G' hn hp hb' hs
  obtain ⟨x,hx,hxy⟩ := lift_invariant G q he n y ⟨hy,hy'⟩
  exact ⟨n,hpos,x,hx.1,fun hx => hne (hxy.symm.trans ((hk _).mpr hx)),hx.2⟩

/-- First part of Proposition 3.3. If there is no positive-degree invariant, the algebra
is finite-dimensional. In the infinite-dimensional case, an invariant of positive
degree in a maximal infinite-dimensional quotient lifts to such an invariant in the
algebra. -/
theorem finite_without_positive
    (G : Generated ρ δ W) (hb : Channel.Braided ρ T)
    (hs : Function.Involutive (antipode k (A:=J)))
    (hi : ∀ n : ℕ, 0 < n → piece ρ W n ≤ ⊥) : Module.Finite k A := by
  by_contra h
  have hn : NoTail W ⊥ := fun _ he => h (finite_of_end G he)
  have hz : Good ρ δ ⊥ := by
    constructor
    · intro g x hx
      rw [Submodule.mem_bot] at hx
      rw [hx,map_zero]
      exact Submodule.zero_mem _
    · intro x hx
      rw [Submodule.mem_bot] at hx
      rw [hx,map_zero]
      exact Submodule.zero_mem _
    · intro x hx y
      rw [Submodule.mem_bot] at hx
      rw [hx,zero_mul]
      exact Submodule.zero_mem _
  obtain ⟨V,hV,H⟩ := maximal_tail G hz hn
  obtain ⟨n,hn,x,hx,hx',he⟩ := invariant_above G hb hs H
  exact hx' (hV (hi n hn ⟨hx,he⟩))

/-- Apply the finite-dimensional criterion to the quotient by a graded
ideal containing the positive invariants, then choose a positive degree
which vanishes in that quotient. -/
theorem tail_of_invariants
    (G : Generated ρ δ W) (hb : Channel.Braided ρ T)
    (hs : Function.Involutive (antipode k (A:=J))) (hU : Good ρ δ U)
    (hi : ∀ n : ℕ, 0 < n → piece ρ W n ≤ U) :
    ∃ d : ℕ, 0 < d ∧ W ^ d ≤ U := by
  let I := idealOf hU hb
  let q := Ideal.Quotient.mkₐ k I
  have hk (x : A) : q x = 0 ↔ x ∈ U := Ideal.Quotient.eq_zero_iff_mem
  have hq : Function.Surjective q := Ideal.Quotient.mkₐ_surjective k _
  obtain ⟨σ,he⟩ := Channel.induced ρ q hq
    (fun g x h => (hk _).mpr (hU.stable _ _ ((hk x).mp h)))
  let τ := Ideal.Quotient.liftₐ I (q.comp δ) (fun x hx => (hk _).mpr (hU.scale _ hx))
  have hd (x : A) : q (δ x) = τ (q x) := rfl
  have G' := generated_map q hq he hd G
  have hb' := Channel.induced_braided _ _ _ q hq he hb
  have h0 (n : ℕ) (hn : 0 < n) : piece σ (W.map q.toLinearMap) n ≤ ⊥ := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := lift_invariant G q he n y hy
    exact hxy.symm.trans ((hk _).mpr (hi n hn hx))
  obtain ⟨d,hpos,h⟩ := degree_end G' (finite_without_positive G' hb' hs h0)
  rw [← Submodule.map_pow] at h
  exact ⟨d,hpos,fun x hx => (hk x).mp (h ⟨x,hx,rfl⟩)⟩

/-- **Proposition 3.3**, with the grading encoded by a degree-one subspace W
and scaling by 2. The invariant ring may be presented by any injective algebra
map with image exactly A^J. -/
theorem proposition_3_3 (G : Generated ρ δ W) (hb : Channel.Braided ρ T)
    (R : Type*) [CommRing R] [Algebra k R] [Algebra R A] [IsScalarTower k R A]
    (hinj : Function.Injective (algebraMap R A))
    (hinv : ∀ r, algebraMap R A r ∈ invSpace ρ)
    (hall : ∀ x ∈ invSpace ρ, ∃ r : R, algebraMap R A r = x) :
    Algebra.FiniteType k R ∧ Module.Finite R A := by
  obtain ⟨d,hd,h⟩ := tail_of_invariants G hb antipode_involutive (good_pos G) piece_pos
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have low : W ^ (n+1) = slice ρ W (n+1) := by
    refine le_antisymm (fun x hx => ?_) (slice_le _)
    exact recover (slice ρ W) (fun i y hy => G.power i y (slice_le _ hy))
      (pos_slice G (h hx)) (G.power (n+1) x hx)
  exact finite_by_invariants G low.le R hinj hinv hall

section Graded
open LeanK6.Statements
variable {B : Type*} [Ring B] [Algebra k B]

theorem proposition_3_3_graded (ρ : J →ₐ[k] End k B)
    (hm : MultActionCompat ρ) (hu : Channel.UnitAction ρ)
    (T : Crossing k J) (hb : Channel.Braided ρ T)
    (𝓑 : ℕ → Submodule k B) [GradedAlgebra 𝓑]
    (hs : ∀ (j : ℕ) (g : J), ∀ x ∈ 𝓑 j, ρ g x ∈ 𝓑 j)
    (hf : (𝓑 1).FG) (hg : Algebra.adjoin k (𝓑 1 : Set B) = ⊤) :
    (∀ x ∈ invariants ρ hm hu, ∀ y, x * y = y * x) ∧
    Algebra.FiniteType k (invariants ρ hm hu) ∧ Module.Finite (invariants ρ hm hu) B := by
  obtain ⟨δ,_,hG⟩ := generated_of_grading ρ hm hu 𝓑 hs hf hg
  have hc : ∀ x ∈ invariants ρ hm hu, ∀ y, x * y = y * x :=
    fun x hx y => invariants_central ρ hb hx y
  let R := invariants ρ hm hu
  let _ : CommRing R := { (inferInstance : Ring R) with
    mul_comm := fun x y => Subtype.ext (hc x.1 x.2 y.1) }
  let _ : Algebra R B := R.val.toRingHom.toAlgebra' (fun r y => hc r.1 r.2 y)
  have _ : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ⟨hc,proposition_3_3 hG hb R Subtype.val_injective (fun r => r.2)
    (fun x hx => ⟨⟨x,hx⟩,rfl⟩)⟩

end Graded

end Divisibility.InvariantHomology
