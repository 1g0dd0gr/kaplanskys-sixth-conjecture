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

public import LeanK6.Rigidity.DiskPeriods.Split
public import LeanK6.ColoredSpheres.RibbonOperators.FuseTurn
public import LeanK6.ColoredSpheres.RibbonOperators.PairPad

@[expose] public section
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Family
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators InvariantIntegral
open LeanK6.Statements.Boundary
open Module DiskBraids DiskBraids.Cable
open scoped TensorProduct
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 8100

namespace LeanK6.Divisibility.BoundaryRigidity.Disks
variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
    {ι : Type} (C : ι → Label ℂ J) (T : Crossing ℂ J)
local notation "U" => fun p => Label.X (wordOf C p)
local notation "Act" => fun p => Label.act (wordOf C p)
local notation "R" => rows C T
local notation "P" => pieces C T

def together {p q : List ι} (f : End ℂ (U p)) (g : End ℂ (U q)) :
    End ℂ (U (p++q)) := (joinOf C p q).conj (TensorProduct.map f g)

theorem together_tmul {p q : List ι} (f : End ℂ (U p)) (g : End ℂ (U q))
    (x : U p) (y : U q) :
    together C f g (joinOf C p q (x ⊗ₜ[ℂ] y)) = joinOf C p q (f x ⊗ₜ[ℂ] g y) := by
  simp only [together,LinearEquiv.conj_apply,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply,
    TensorProduct.map_tmul]

theorem together_eqv {p q : List ι} (f : End ℂ (U p)) (g : End ℂ (U q))
    (hf : Equivariant (Act p) (Act p) f) (hg : Equivariant (Act q) (Act q) g) :
    Equivariant (Act (p++q)) (Act (p++q)) (together C f g) := by
  intro j z
  obtain ⟨w,rfl⟩ := (joinOf C p q).surjective z
  have eq (y) : Act (p++q) j (joinOf C p q y) = joinOf C p q (pair (Act p) (Act q) j y) :=
    (join_equiv C p q j y).symm
  rw [eq]
  simp only [together,LinearEquiv.conj_apply,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply,
    eq]
  exact congrArg (joinOf C p q) (pair_map _ _ _ _ _ _ hf hg j w)

theorem together_assoc {p q l : List ι} (f : End ℂ (U p)) (g : End ℂ (U q))
    (h : End ℂ (U l)) (z : U ((p++q)++l)) :
    changeOf C (List.append_assoc p q l) (together C (together C f g) h z) =
      together C f (together C g h) (changeOf C (List.append_assoc p q l) z) := by
  obtain ⟨w,rfl⟩ := (joinOf C (p++q) l).surjective z
  induction w using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    obtain ⟨v,rfl⟩ := (joinOf C p q).surjective x
    induction v using TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [map_add,TensorProduct.add_tmul,hx,hy]
    | tmul x' y' => rw [together_tmul,together_tmul,join_assoc,join_assoc,together_tmul,
        together_tmul]

def respects (p : List ι) (e : End ℂ (U p)) (a l : ℕ) : Prop :=
  ∃ F : U p ≃ₗ[ℂ] U p, Tracks C T (twist p.length a l) F ∧ ∀ x, F (e x) = e (F x)

theorem respects_change {p q : List ι} (h : p = q) {f : End ℂ (U p)} {g : End ℂ (U q)}
    (eq : ∀ x, changeOf C h (f x) = g (changeOf C h x)) {a l : ℕ}
    (ok : respects C T p f a l) : respects C T q g a l := by
  subst q
  have w : f = g := LinearMap.ext eq
  rwa [← w]

theorem respects_pair {p q : List ι} {f : End ℂ (U p)} {g : End ℂ (U q)}
    {u : U p ≃ₗ[ℂ] U p} {v : U q ≃ₗ[ℂ] U q}
    (hu : ∀ x, u (f x) = f (u x)) (hv : ∀ x, v (g x) = g (v x))
    (x : U (p++q)) :
    mapJoin C u v (together C f g x) = together C f g (mapJoin C u v x) := by
  obtain ⟨w,rfl⟩ := (joinOf C p q).surjective x
  induction w using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | tmul x y => rw [together_tmul,mapJoin_tmul,mapJoin_tmul,together_tmul,hu,hv]

theorem respects_pre (p : List ι) (f : End ℂ (U p)) {q : List ι} {g : End ℂ (U q)}
    {a l : ℕ} (ok : respects C T q g a l) :
    respects C T (p++q) (together C f g) (p.length + a) l := by
  obtain ⟨F,ht,he⟩ := ok
  exact ⟨_,ht.preTwist p,respects_pair C (fun _ => rfl) he⟩

variable (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
    (hC : ∀ i, (C i).act T.curl = 1)
include hs hC in
theorem respects_front {p q : List ι} (f : End ℂ (U p)) (g : End ℂ (U q))
    (hf : Equivariant (Act p) (Act p) f) :
    respects C T (p++q) (together C f g) 0 p.length := by
  refine ⟨_,(tracks_whole C T p).postTwist q (by omega),respects_pair C ?_ (fun _ => rfl)⟩
  intro x
  rw [whole_rigid T C hC _ _ hs,whole_rigid T C hC _ _ hs,hf]

end LeanK6.Divisibility.BoundaryRigidity.Disks
