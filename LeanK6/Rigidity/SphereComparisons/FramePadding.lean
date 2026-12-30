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

public import LeanK6.Rigidity.SphereComparisons.Padding
public import LeanK6.Rigidity.FramedBraids.Units
public import LeanK6.Rigidity.Cohomology.Sphere.MatchedFrames

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 760000
set_option synthInstance.maxSize 5200
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4400

/-!
# Appending auxiliary pairs to a framed braid

The chosen representative fixes the auxiliary disk. Its braid is extended by the
identity, and all new frame winding numbers are zero. The two splitting maps therefore
intertwine the operators including the marking phases.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators
open LeanK6.TraceBounds.AntipodeTrace LeanK6.GroundField FourFaces
open Geo.Latitude

section
variable {α k : Type*} [Field k] (p q : List α)

def extendWind (z : Torus.Wind (Fin p.length)) :
    Torus.Wind (Fin (p ++ q).length) :=
  fun i => if h : i.val < p.length then z ⟨i.val, h⟩ else 1

theorem winding_append (θ : α → kˣ) (z : Torus.Wind (Fin p.length)) :
    windingScalar (p ++ q) θ (extendWind p q z) = windingScalar p θ z := by
  let e : Fin p.length → Fin (p ++ q).length :=
    fun i => ⟨i.val, by rw [List.length_append]; exact i.isLt.trans_le (Nat.le_add_right _ _)⟩
  have hi : Function.Injective e := by
    intro i j h
    exact Fin.ext (congrArg (fun x : Fin (p ++ q).length => x.val) h)
  change (∏ i, θ ((p ++ q).get i) ^ (extendWind p q z i).toAdd) =
    ∏ i, θ (p.get i) ^ (z i).toAdd
  symm
  refine Fintype.prod_of_injective e hi _ _ ?_ ?_
  · intro i hn
    have h : ¬i.val < p.length := fun ht => hn ⟨⟨i.val, ht⟩, Fin.ext rfl⟩
    rw [extendWind, dite_eq_right h, toAdd_one, zpow_zero]
  intro i
  have h : (p ++ q).get (e i) = p.get i := by
    simp only [List.get_eq_getElem]
    exact List.getElem_append_left i.isLt
  rw [h, extendWind, dite_eq_left (show (e i).val < p.length from i.isLt)]

end

section
variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[k] SplitAlg k d) (T : LeanK6.ColoredSpheres.Braid.Crossing k J)
  (hs : Function.Involutive (HopfAlgebra.antipode k (A := J)))
  (H : Integral k J) (p : List (Fin n))

local notation "V" => fun w => invSpace (Label.act (word e w))
local notation "R" => fun w => framedAction w (curlUnit e T hs) (artinAction e T w)

include H in
theorem framed_extension (m : ℕ) :
    ∃ q : List (Fin n), (∀ i, m ≤ tally (p ++ q) i) ∧
      ∃ (a : V p →ₗ[k] V (p ++ q)) (b : V (p ++ q) →ₗ[k] V p),
      Function.LeftInverse b a ∧ ∀ g : Γ p, ∃ u : Γ (p ++ q),
        Geo.SphericalChart.FramedMotion.Matched.Extended (by simp) g u ∧
        (∀ x, R (p ++ q) u (a x) = a (R p g x)) ∧
        (∀ y, b (R (p ++ q) u y) = R p g (b y)) := by
  obtain ⟨q, count, a, b, inv, commute⟩ :=
    Padding.direct_summand (letter e) T p H (partner e hs) m
  refine ⟨q, count, a, b, inv, ?_⟩
  intro g
  obtain ⟨t, z, rfl⟩ := braid_wind p g
  let u := Padding.padBraid (letter e) T p q t
  refine ⟨braid (p ++ q) u * wind (p ++ q) (extendWind p q z), ?_, ?_, ?_⟩
  · refine ⟨t,u,z,extendWind p q z,rfl,rfl,rfl,?_,?_⟩
    · intro i
      rw [extendWind,dite_eq_left (show (Fin.castLE (show p.length ≤ (p ++ q).length
        by simp) i).val < p.length from i.isLt)]
      rfl
    intro j hj
    rw [extendWind,dite_eq_right (not_lt.mpr hj)]
  · intro x
    rw [framedAction_pair, framedAction_pair, winding_append,
      LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
    exact congrArg (fun v => (windingScalar p (curlUnit e T hs) z).val • v) ((commute t).1 x)
  intro y
  rw [framedAction_pair, framedAction_pair, winding_append,
    LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
  exact congrArg (fun v => (windingScalar p (curlUnit e T hs) z).val • v) ((commute t).2 y)

include H in
theorem framed_section (m : ℕ) :
    ∃ q : List (Fin n), (∀ i, m ≤ tally (p ++ q) i) ∧
      ∃ (a : V p →ₗ[k] V (p ++ q)) (b : V (p ++ q) →ₗ[k] V p),
      Function.LeftInverse b a ∧ ∀ g : Γ p, ∃ u : Γ (p ++ q),
        (∀ x, R (p ++ q) u (a x) = a (R p g x)) ∧
        (∀ y, b (R (p ++ q) u y) = R p g (b y)) := by
  obtain ⟨q, count, a, b, inv, commute⟩ := framed_extension e T hs H p m
  refine ⟨q, count, a, b, inv, fun g => ?_⟩
  obtain ⟨u, _, hu⟩ := commute g
  exact ⟨u,hu⟩
end

end LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts
end
