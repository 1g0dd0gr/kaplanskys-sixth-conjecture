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

public import LeanK6.Rigidity.Cohomology.Extension.SheafEdge
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Depth in the normal-crossing filtration is intrinsic. In two charts
meeting at a point, a sufficiently small punctured product in one
contains a small meridian torus from the other. The angular projection
retracts that torus. The corresponding inequality on the ranks of the
winding groups holds in both directions.
-/

noncomputable section

namespace LeanK6.PeriodMaps.Sphere.Geo.SNC.Depth

open LeanK6.PeriodMaps.Atlas PathClasses
open Set Metric Topology
open scoped Classical

set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 70000
set_option synthInstance.maxSize 1300
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false

variable {K L : Type} [Fintype K] [Fintype L]

theorem wind_rank (f : Wind L →* Wind K) (h : Function.Surjective f) :
    Fintype.card K ≤ Fintype.card L := by
  let g : (L → ℤ) →+ (K → ℤ) := {
    toFun u i := (f (fun k => Multiplicative.ofAdd (u k)) i).toAdd
    map_zero' := by
      funext i
      exact congrArg (fun z : Wind K => (z i).toAdd) (map_one f)
    map_add' := by
      intro a b
      funext i
      exact congrArg (fun z : Wind K => (z i).toAdd)
        (map_mul f (fun k => Multiplicative.ofAdd (a k))
          (fun k => Multiplicative.ofAdd (b k)))
  }
  have hs : Function.Surjective g.toIntLinearMap := by
    intro v
    obtain ⟨u, hu⟩ := h (fun i => Multiplicative.ofAdd (v i))
    refine ⟨fun k => (u k).toAdd, ?_⟩
    funext i
    exact congrArg (fun z : Wind K => (z i).toAdd) hu
  have he := g.toIntLinearMap.rank_le_of_surjective hs
  rw [rank_fun', rank_fun'] at he
  exact_mod_cast he

def torusWind (K : Type) : Wind K ≃* FundamentalGroup (K → Circle) 1 :=
  (MulEquiv.piCongrRight (fun _ => circleWind)).trans (PathClasses.pi (1 : K → Circle))

theorem piOne_retract {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (g : C(B, A)) (h : Function.LeftInverse g f) (x : A) :
    Function.Surjective (pushAt g (h x)) := by
  have e : (pushAt g (h x)).comp (pushAt f (rfl : f x = f x)) = MonoidHom.id _ := by
    rw [pushAt_comp, pushAt_congr (g.comp f) (ContinuousMap.id A) _ rfl h, pushAt_id]
  exact fun z => ⟨pushAt f rfl z, DFunLike.congr_fun e z⟩

theorem torus_rank {Z : Type*} [TopologicalSpace Z] [SimplyConnectedSpace Z]
    (f : C(K → Circle, Poly L true × Z)) (g : C(Poly L true × Z, K → Circle))
    (h : Function.LeftInverse g f) :
    Fintype.card K ≤ Fintype.card L := by
  let a := (f 1).1
  let z := (f 1).2
  let r : Wind L →* FundamentalGroup (Poly L true × Z) (f 1) :=
    (push (atZ z : C(Poly L true, Poly L true × Z)).continuous a).comp
      (polyWind a).toMonoidHom
  have hr : Function.Surjective r := (atZ_onto a z).comp (polyWind a).surjective
  exact wind_rank ((torusWind K).symm.toMonoidHom.comp ((pushAt g (h 1)).comp r))
    ((torusWind K).symm.surjective.comp ((piOne_retract f g h 1).comp hr))

variable {J : Type} [Fintype J] [Nonempty J]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

abbrev Branch (z : Poly J false × F) := {i : J // (z.1 i).val = 0}

abbrev depth (z : Poly J false × F) := Fintype.card (Branch z)

theorem all_zero (z : Poly J false × F) :
    depth z = Fintype.card J ↔ z ∈ center J F := by
  change Fintype.card {i : J // (z.1 i).val = 0} = Fintype.card J ↔ (ambient J F z).1 = 0
  constructor
  · intro h
    have b : Function.Bijective (Subtype.val : Branch z → J) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, h⟩
    funext i
    obtain ⟨i, rfl⟩ := b.surjective i
    exact i.property
  · intro h
    exact Fintype.card_congr {
      toFun i := i.val
      invFun i := ⟨i, congrFun h i⟩
      left_inv _ := rfl
      right_inv _ := rfl
    }

theorem depth_le (z : Poly J false × F) : depth z ≤ Fintype.card J :=
  Fintype.card_le_of_injective Subtype.val Subtype.val_injective

/-- A small product neighborhood in complex coordinates. Nonvanishing
coordinates at the center stay nonzero throughout this neighborhood. -/
structure Box (z : Poly J false × F) (O : Set (Poly J false × F)) where
  ε : ℝ
  pos : 0 < ε
  small : ε ≤ 1
  inside : ball (ambient J F z) ε ⊆ ambient J F '' O
  clean : ∀ w ∈ ball (ambient J F z) ε, ∀ i, (z.1 i).val ≠ 0 → w.1 i ≠ 0

theorem box_exists (z : Poly J false × F) (O : Set (Poly J false × F))
    (h : IsOpen O) (hz : z ∈ O) : Nonempty (Box z O) := by
  let A (i : J) := {w : (J → ℂ) × F | (z.1 i).val ≠ 0 → w.1 i ≠ 0}
  have ho : IsOpen (⋂ i, A i) := by
    apply isOpen_iInter_of_finite
    intro i
    by_cases hi : (z.1 i).val = 0
    · simp [A, hi]
    · simpa [A, hi] using
        (isOpen_ne_fun ((continuous_apply i).comp (continuous_fst :
          Continuous (Prod.fst : (J → ℂ) × F → (J → ℂ)))) continuous_const :
          IsOpen {w : (J → ℂ) × F | w.1 i ≠ 0})
  have hab := (ambient_isOpenEmbedding J F).isOpenMap O h
  have hm : ambient J F z ∈ ambient J F '' O ∩ ⋂ i, A i :=
    ⟨⟨z, hz, rfl⟩, Set.mem_iInter.mpr (fun _ e => e)⟩
  obtain ⟨δ, hd, hδ⟩ := Metric.isOpen_iff.mp (hab.inter ho) _ hm
  have he := (ball_subset_ball (min_le_left δ 1)).trans hδ
  exact ⟨min δ 1, lt_min hd zero_lt_one, min_le_right _ _,
    fun _ hx => (he hx).1, fun _ hx i => Set.mem_iInter.mp (he hx).2 i⟩

namespace Box

variable {z : Poly J false × F} {O : Set (Poly J false × F)} (B : Box z O)

abbrev Smooth := ↥(ball (ambient J F z) B.ε)

instance smoothSimplyConnected : SimplyConnectedSpace B.Smooth := by
  let : ContractibleSpace B.Smooth := Metric.contractibleSpace_ball B.pos
  infer_instance

theorem normal_small (w : B.Smooth) (i : J) : ‖w.val.1 i‖ < 1 := by
  obtain ⟨t, _, e⟩ := B.inside w.property
  rw [← e]
  exact (t.1 i).property.1

theorem coord_close (w : B.Smooth) (i : J) :
    dist (w.val.1 i) (z.1 i).val < B.ε := by
  have h := w.property
  rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_pi_lt_iff B.pos] at h
  exact h.1 i

theorem scaled_small (a : Piece true) : ‖(B.ε : ℂ) * a.val‖ < B.ε := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos B.pos]
  exact (mul_lt_mul_of_pos_left a.property.1 B.pos).trans_eq (mul_one _)

def fill (u : Poly (Branch z) true) (w : B.Smooth) : Poly J true × F :=
  ((fun i => if h : (z.1 i).val = 0 then
    ⟨(B.ε : ℂ) * (u ⟨i, h⟩).val,
      (B.scaled_small _).trans_le B.small,
      fun _ => mul_ne_zero (Complex.ofReal_ne_zero.mpr B.pos.ne') ((u _).property.2 rfl)⟩
   else ⟨w.val.1 i, B.normal_small w i, fun _ => B.clean _ w.property i h⟩), w.val.2)

theorem fill_continuous :
    Continuous (fun a : Poly (Branch z) true × B.Smooth => B.fill a.1 a.2) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) ?_
  · by_cases h : (z.1 i).val = 0
    · simp only [dite_eq_left h]
      fun_prop
    · simp only [dite_eq_right h]
      fun_prop
  · exact continuous_snd.comp (continuous_subtypeVal.comp continuous_snd)

theorem fill_close (u : Poly (Branch z) true) (w : B.Smooth) :
    ambient J F (tangentForget J (B.fill u w)) ∈ ball (ambient J F z) B.ε := by
  have hw := w.property
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at hw
  rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_pi_lt_iff B.pos]
  refine ⟨fun i => ?_, hw.2⟩
  change dist ((B.fill u w).1 i).val (z.1 i).val < B.ε
  by_cases h : (z.1 i).val = 0
  · simp only [fill, h, dist_zero_right]
    exact B.scaled_small _
  · simp only [fill, dite_eq_right h]
    exact B.coord_close w i

theorem fill_mem (u : Poly (Branch z) true) (w : B.Smooth) :
    tangentForget J (B.fill u w) ∈ O := by
  obtain ⟨t, ht, e⟩ := B.inside (B.fill_close u w)
  exact (ambient_isOpenEmbedding J F).injective e ▸ ht

def unpack (t : Poly J true × F)
    (h : ambient J F (tangentForget J t) ∈ ball (ambient J F z) B.ε) :
    Poly (Branch z) true × B.Smooth :=
  (fun i => ⟨(t.1 i.val).val / (B.ε : ℂ), by
      constructor
      · have he := B.coord_close ⟨_, h⟩ i.val
        rw [i.property, dist_zero_right] at he
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos B.pos, div_lt_iff₀ B.pos,
          one_mul]
        exact he
      · intro _
        exact div_ne_zero ((t.1 i.val).property.2 rfl) (Complex.ofReal_ne_zero.mpr B.pos.ne')⟩,
    ⟨_, h⟩)

theorem unpack_continuous {A : Type*} [TopologicalSpace A]
    (t : C(A, Poly J true × F))
    (h : ∀ a, ambient J F (tangentForget J (t a)) ∈ ball (ambient J F z) B.ε) :
    Continuous (fun a => B.unpack (t a) (h a)) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) ?_
  · fun_prop
  · exact ((ambient_isOpenEmbedding J F).continuous.comp
      ((tangentForget J (Z := F)).continuous.comp t.continuous)).subtype_mk _

theorem fill_unpack (t : Poly J true × F)
    (h : ambient J F (tangentForget J t) ∈ ball (ambient J F z) B.ε) :
    B.fill (B.unpack t h).1 (B.unpack t h).2 = t := by
  refine Prod.ext ?_ rfl
  funext i
  apply Subtype.ext
  by_cases hi : (z.1 i).val = 0
  · simp only [fill, dite_eq_left hi, unpack]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr B.pos.ne')
  · simp only [fill, dite_eq_right hi, unpack]
    rfl

def angles (z : Poly J false × F) : C(Poly J true × F, Branch z → Circle) :=
  ⟨fun t i => direction (t.1 i.val).val ((t.1 i.val).property.2 rfl),
    continuous_pi fun i => direction_continuous
      (fun t : Poly J true × F => (t.1 i.val).val) (by fun_prop) (fun t => (t.1 i.val).property.2 rfl)⟩

def circleHalf (c : Circle) : Piece true :=
  ⟨((1/2 : ℝ) : ℂ) * c, by
    constructor
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe]
      norm_num
    · intro _
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by norm_num)) c.coe_ne_zero⟩

def front : C(Branch z → Circle, Poly J true × F) where
  toFun u := B.fill (fun i => circleHalf (u i))
    ⟨ambient J F z, mem_ball_self B.pos⟩
  continuous_toFun := by
    apply B.fill_continuous.comp
      (f := fun u : Branch z → Circle => ((fun i => circleHalf (u i)),
        (⟨ambient J F z, mem_ball_self B.pos⟩ : B.Smooth)))
    refine Continuous.prodMk (continuous_pi fun i => ?_) continuous_const
    simp only [circleHalf]
    fun_prop

theorem angles_front (u : Branch z → Circle) : angles z (B.front u) = u := by
  funext i
  change direction ((B.fill (fun k => circleHalf (u k))
    ⟨ambient J F z, mem_ball_self B.pos⟩).1 i.val).val
      (((B.front u).1 i.val).property.2 rfl) = u i
  simp only [fill, dite_eq_left i.property, circleHalf]
  have e := direction_ray (B.ε * (1/2)) (mul_pos B.pos (by norm_num)) (u i)
  simpa only [Complex.ofReal_mul, mul_assoc] using e

end Box

section Transition

variable {X Y A : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A]
  {j : C(X,Y)} (P : Patch J F j) (inj : Function.Injective j)
  (u : C(A, X)) (h : ∀ a, j (u a) ∈ Set.range P.whole)

include inj h in
theorem part_mem (a : A) : u a ∈ Set.range P.part := by
  obtain ⟨z, hz⟩ := h a
  obtain ⟨t, rfl⟩ := P.precise z ⟨u a, hz.symm⟩
  exact ⟨t, inj ((P.square t).symm.trans hz)⟩

def coords : C(A, Poly J true × F) where
  toFun a := (part_mem P inj u h a).choose
  continuous_toFun := by
    apply P.restrict.isInducing.continuous_iff.mpr
    have e : (P.part ∘ fun a => (part_mem P inj u h a).choose) = u :=
      funext fun a => (part_mem P inj u h a).choose_spec
    rw [e]
    exact u.continuous

theorem part_coords (a : A) : P.part (coords P inj u h a) = u a :=
  (part_mem P inj u h a).choose_spec

variable {M : Type} [Fintype M] [Nonempty M] {G : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  (Q : Patch M G j)

include inj in
theorem depth_le_of_eq (z : Poly J false × F) (w : Poly M false × G)
    (e : P.whole z = Q.whole w) : depth z ≤ depth w := by
  let O := Q.whole ⁻¹' Set.range P.whole
  obtain ⟨R⟩ := box_exists w O (P.full.isOpen_range.preimage Q.whole.continuous)
    ⟨z, e⟩
  let big : C(Poly (Branch w) true × R.Smooth, X) :=
    ⟨fun a => Q.part (R.fill a.1 a.2), Q.part.continuous.comp R.fill_continuous⟩
  have hb (a : Poly (Branch w) true × R.Smooth) : j (big a) ∈ Set.range P.whole := by
    change j (Q.part (R.fill a.1 a.2)) ∈ _
    rw [← Q.square]
    exact R.fill_mem a.1 a.2
  let g := (Box.angles z).comp (coords P inj big hb)
  let W := Q.whole '' (ambient M G ⁻¹' ball (ambient M G w) R.ε)
  have wo : IsOpen W := Q.full.isOpenMap _ (isOpen_ball.preimage
    (ambient_isOpenEmbedding M G).continuous)
  obtain ⟨S⟩ := box_exists z (P.whole ⁻¹' W) (wo.preimage P.whole.continuous)
    ⟨w, mem_ball_self R.pos, e.symm⟩
  let small := P.part.comp S.front
  have hs (a : Branch z → Circle) : j (small a) ∈ W := by
    change j (P.part (S.front a)) ∈ _
    rw [← P.square]
    exact S.fill_mem (fun i => Box.circleHalf (a i))
      ⟨ambient J F z, mem_ball_self S.pos⟩
  have hr (a : Branch z → Circle) : j (small a) ∈ Set.range Q.whole := by
    obtain ⟨t, _, et⟩ := hs a
    exact ⟨t, et⟩
  let t := coords Q inj small hr
  have near (a : Branch z → Circle) :
      ambient M G (tangentForget M (t a)) ∈ ball (ambient M G w) R.ε := by
    obtain ⟨v, hv, ev⟩ := hs a
    have ht : Q.whole (tangentForget M (t a)) = j (small a) :=
      (Q.square _).trans (congrArg j (part_coords Q inj small hr a))
    rw [Q.full.injective (ht.trans ev.symm)]
    exact hv
  let f : C(Branch z → Circle, Poly (Branch w) true × R.Smooth) :=
    ⟨fun a => R.unpack (t a) (near a), R.unpack_continuous t near⟩
  apply torus_rank f g
  intro a
  have he : big (f a) = small a := by
    change Q.part (R.fill (R.unpack (t a) (near a)).1 (R.unpack (t a) (near a)).2) = _
    rw [R.fill_unpack]
    exact part_coords Q inj small hr a
  have he' : coords P inj big hb (f a) = S.front a :=
    P.restrict.injective ((part_coords P inj big hb (f a)).trans he)
  change Box.angles z (coords P inj big hb (f a)) = a
  rw [he', S.angles_front]

include inj in
theorem depth_eq (z : Poly J false × F) (w : Poly M false × G)
    (e : P.whole z = Q.whole w) : depth z = depth w :=
  le_antisymm (depth_le_of_eq P inj Q z w e) (depth_le_of_eq Q inj P w z e.symm)

end Transition

end LeanK6.PeriodMaps.Sphere.Geo.SNC.Depth
