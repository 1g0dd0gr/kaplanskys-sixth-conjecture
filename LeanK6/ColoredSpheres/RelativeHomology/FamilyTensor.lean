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

public import LeanK6.ColoredSpheres.RelativeHomology.Family

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! The universal property survives tensor products, with no injectivity
or semisimplicity assumptions. Both quotient maps act on the same
tensor, and changes in one factor do not require changes in the other. -/
noncomputable section
open Module TensorProduct
namespace LeanK6.PeriodMaps.Family
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 3500
universe u v w
variable {k : Type u} [Field k]
variable (P Q : Pieces k)
  (hP : Descends.{u,max u v} P) (hQ : Descends.{u,max u v} Q) (small : Descends.{u,v} Q)
  {M : Type v} [AddCommGroup M] [Module k M]
  (F : ∀ t, (prod P Q).leaf t →ₗ[k] M) (hf : compatible (prod P Q) F)

def right (i : P.index) (j : Q.index) : Q.leaf j →ₗ[k] P.leaf i →ₗ[k] M :=
  (TensorProduct.curry (F (i,j))).flip

include hf in
theorem right_compatible (i : P.index) : compatible Q (right P Q F i) := by
  intro j l g hg y
  apply LinearMap.ext
  intro x
  have e := hf _ (together P Q (P.stay i) hg) (x ⊗ₜ[k] y)
  erw [TensorProduct.congr_tmul] at e
  exact e

include hf hQ in
theorem factor_right :
    ∃ G : ∀ i, Q.total →ₗ[k] P.leaf i →ₗ[k] M,
      ∀ i j y x, G i (Q.q j y) x = F (i,j) (x ⊗ₜ[k] y) := by
  have h (i : P.index) := (hQ _ (right_compatible P Q F hf i)).exists
  choose G hG using h
  exact ⟨G,fun i j y x => LinearMap.congr_fun (hG i j y) x⟩

include hf hP hQ small in
theorem factor_prod :
    ∃ G : P.total →ₗ[k] Q.total →ₗ[k] M,
      ∀ i j x y, G (P.q i x) (Q.q j y) = F (i,j) (x ⊗ₜ[k] y) := by
  obtain ⟨G,hG⟩ := factor_right P Q hQ F hf
  have hF : compatible P (fun i => (G i).flip) := by
    intro i l f h x
    apply small.ext Q
    intro j y
    change G l (Q.q j y) (f x) = G i (Q.q j y) x
    rw [hG,hG]
    have eq := hf _ (together P Q h (Q.stay j)) (x ⊗ₜ[k] y)
    erw [TensorProduct.congr_tmul] at eq
    exact eq
  obtain ⟨H,hH⟩ := (hP _ hF).exists
  refine ⟨H,fun i j x y => ?_⟩
  rw [hH]
  exact hG i j y x

include hP small in
theorem prod_ext {a b : P.total ⊗[k] Q.total →ₗ[k] M}
    (he : ∀ i j x y, a (P.q i x ⊗ₜ[k] Q.q j y) = b (P.q i x ⊗ₜ[k] Q.q j y)) :
    a = b := by
  have hh : TensorProduct.curry a = TensorProduct.curry b := by
    apply hP.ext P
    intro i x
    apply small.ext Q
    intro j y
    exact he i j x y
  apply TensorProduct.ext'
  intro x y
  exact LinearMap.congr_fun (LinearMap.congr_fun hh x) y

include hP hQ small in
theorem descends_prod : Descends.{u,v} (prod P Q) := by
  intro L instAdd instMod Φ hΦ
  obtain ⟨H,hH⟩ := factor_prod P Q hP hQ small Φ hΦ
  have hl : ∀ t x, TensorProduct.lift H ((prod P Q).q t x) = Φ t x := by
    rintro ⟨i,j⟩ x
    change P.leaf i ⊗[k] Q.leaf j at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y =>
      change TensorProduct.lift H (TensorProduct.map (P.q i) (Q.q j) (x ⊗ₜ[k] y)) = _
      rw [TensorProduct.map_tmul,TensorProduct.lift.tmul,hH]
  refine ⟨TensorProduct.lift H, hl, ?_⟩
  intro a ha
  apply prod_ext P Q hP small
  intro i j x y
  have h := (ha (i,j) (x ⊗ₜ[k] y)).trans (hl (i,j) (x ⊗ₜ[k] y)).symm
  change a (TensorProduct.map (P.q i) (Q.q j) (x ⊗ₜ[k] y)) =
    TensorProduct.lift H (TensorProduct.map (P.q i) (Q.q j) (x ⊗ₜ[k] y)) at h
  rwa [TensorProduct.map_tmul] at h

end LeanK6.PeriodMaps.Family

