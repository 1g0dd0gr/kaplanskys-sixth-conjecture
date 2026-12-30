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

public import LeanK6.ColoredSpheres.RelativeHomology.Cups
public import LeanK6.ColoredSpheres.RelativeHomology.Surjectivity

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
The suffix inclusion of braid groups exhibits a loop on an arbitrary word as a
quotient of a loop on a word with sufficiently many occurrences of each color.
-/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.PeriodMaps.Padding
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.TraceBounds.AntipodeTrace LeanK6.GroundField InvariantIntegral FourFaces
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000
universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]
variable {I : Type w} (C : I → Label k J) {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)
  (T : Crossing k J)
local notation "U" => fun p => Label.X (wordOf C p)
local notation "A" => fun p => Label.act (wordOf C p)

variable (p q : List I) (E : Integral k J)

def prolong (g : loopsOf C T p) : loopsOf C T (p++q) :=
  ⟨mapJoin C g.val (LinearEquiv.refl k (U q)),(loop_walk C T g).suffix q⟩

def discard (f : Dual k (U q)) : U (p++q) →ₗ[k] U p :=
  (squeeze (U p) f).comp (joinOf C p q).symm.toLinearMap

theorem discard_join (f : Dual k (U q)) (x : U p) (y : U q) :
    discard C p q f (joinOf C p q (x ⊗ₜ[k] y)) = f y • x := by
  rw [discard,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply,squeeze_apply]

theorem discard_natural (f : Dual k (U q)) (g : loopsOf C T p) (x : U (p++q)) :
    discard C p q f ((prolong C T p q g).val x) = g.val (discard C p q f x) := by
  obtain ⟨z,rfl⟩ := (joinOf C p q).surjective x
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    change discard C p q f (mapJoin C g.val (LinearEquiv.refl k (U q))
      (joinOf C p q (x ⊗ₜ[k] y))) = _
    rw [mapJoin_tmul,discard_join,discard_join,LinearEquiv.refl_apply,map_smul]

def retract (f : Dual k (U q)) : invSpace (A (p++q)) →ₗ[k] invSpace (A p) :=
  ((P E (A p)).comp (discard C p q f)).comp (invSpace (A (p++q))).subtype

theorem retract_cup (f : Dual k (U q)) (y : invSpace (A q)) (hy : f y.val = 1)
    (x : invSpace (A p)) : retract C p q E f (cup C p q x y) = x := by
  change P E (A p) (discard C p q f (joinOf C p q (x.val ⊗ₜ[k] y.val))) = _
  rw [discard_join,hy,one_smul,P_inv]

theorem retract_action (f : Dual k (U q)) (g : loopsOf C T p) (x : invSpace (A (p++q))) :
    retract C p q E f (fixedOf C T (p++q) (prolong C T p q g) x) =
      fixedOf C T p g (retract C p q E f x) := by
  change P E (A p) (discard C p q f ((prolong C T p q g).val x.val)) = _
  rw [discard_natural]
  exact (LinearMap.congr_fun (natural E (A p) (A p) g.val.toLinearMap
    (loop_walk C T g).equiv) (discard C p q f x.val)).symm

include E in
theorem cup_quotient (h : HasCup C q) :
    ∃ b : invSpace (A (p++q)) →ₗ[k] invSpace (A p), Function.Surjective b ∧
      ∀ (g : loopsOf C T p) x, b (fixedOf C T (p++q) (prolong C T p q g) x) =
        fixedOf C T p g (b x) := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨f,hf⟩ := dual_vector (k:=k)
    (show y.val ≠ 0 from fun h => hy (Subtype.ext h))
  exact ⟨retract C p q E f,fun x => ⟨cup C p q x y,retract_cup C p q E f y hf x⟩,
    retract_action C T p q E f⟩

variable [Fintype I] [DecidableEq I]

include E in
theorem large_artin_block (partners : ∀ i : I, ∃ j, HasCup C [i,j])
    (m : ℕ) (g : loopsOf C T p) :
    ∃ w : List I, (∀ i, m ≤ tally w i) ∧
      ∃ (u : DiskBraids.colored w) (a : invSpace (A w) →ₗ[k] invSpace (A p)),
        Function.Surjective a ∧ ∀ x, a (artinOf C T w u x) = fixedOf C T p g (a x) := by
  obtain ⟨q,hq,hm⟩ := cup_abundant C partners m Finset.univ
  obtain ⟨b,hb,he⟩ := cup_quotient C T p q E hq
  obtain ⟨u,hu⟩ := artinLoops_surj C T _ (prolong C T p q g)
  refine ⟨p++q,fun i => ?_,u,b,hb,fun x => ?_⟩
  · rw [tally_append]
    exact (hm i (Finset.mem_univ _)).trans (Nat.le_add_left _ _)
  · rw [artinOf,MonoidHom.comp_apply,hu]
    exact he g x

include E in
theorem all_lattices (partners : ∀ i : I, ∃ j, HasCup C [i,j])
    (m : ℕ)
    (large : ∀ w : List I, (∀ i, m ≤ tally w i) → ∀ u : DiskBraids.colored w,
      StableLattice (artinOf C T w u))
    (g : loopsOf C T p) : StableLattice (fixedOf C T p g) := by
  obtain ⟨w,hw,u,a,ha,he⟩ := large_artin_block C T p E partners m g
  exact (large w hw u).representation (fixedOf C T p) g a ha he

end LeanK6.PeriodMaps.Padding
