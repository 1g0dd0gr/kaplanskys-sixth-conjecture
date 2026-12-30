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

public import LeanK6.TensorNorms.WordNorms.Prism

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Abstract calculus of moving subspaces over the bounded sequence algebra -/
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 4900
namespace LeanK6.Power.Half.Double
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.TraceBounds.Center
open scoped Kronecker

open Filter
variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t} {N : ℕ}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
    {U V W Z : Letter.{0} t (read b)}

namespace Prism.Staged
variable {A : Prism U V} {f g : ℕ → Matrix V.V U.V (Local p)}
    {h : ∀ k, f k ∈ Maps U V}

theorem maps (q : A.Staged f) (k : ℕ) : f k ∈ Maps U V := by
  induction q with
  | lane i => exact (A.basis k i).property
  | zero => exact (Maps U V).zero_mem
  | plus _ _ ih jh => exact (Maps U V).add_mem ih jh
  | scale _ _ ih => exact (Maps U V).smul_mem _ ih

theorem coeff (q : A.Staged f) (i : A.Ix) :
    Shield (fun k => (A.basis k).repr ⟨_,q.maps k⟩ i) := by
  induction q with
  | lane j =>
    change Shield (fun k => (A.basis k).repr (A.basis k j) i)
    simp only [Basis.repr_self]
    exact Shield.const _
  | zero =>
    change Shield (fun k => (A.basis k).repr 0 i)
    simp only [map_zero,Finsupp.zero_apply]
    exact Shield.const _
  | plus hx hy ih jh =>
    change Shield (fun k => (A.basis k).repr (⟨_,hx.maps k⟩ + ⟨_,hy.maps k⟩) i)
    simp only [map_add,Finsupp.add_apply]
    exact ih.add jh
  | @scale c f hc hf ih =>
    change Shield (fun k => (A.basis k).repr (c k • (⟨_,hf.maps k⟩ : Maps U V)) i)
    simp only [map_smul,Finsupp.smul_apply,smul_eq_mul]
    exact hc.mul ih

theorem sum_finset {I : Type*} (s : Finset I) (g : ℕ → I → Matrix V.V U.V (Local p))
    (h : ∀ i, A.Staged (fun k => g k i)) :
    A.Staged (fun k => ∑ i ∈ s, g k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).plus ih

theorem sum {I : Type*} [Fintype I] (g : ℕ → I → Matrix V.V U.V (Local p))
    (h : ∀ i, A.Staged (fun k => g k i)) :
    A.Staged (fun k => ∑ i, g k i) := sum_finset _ g h

theorem of_coeff (f : ℕ → Maps U V)
    (h : ∀ i, Shield (fun k => (A.basis k).repr (f k) i)) :
    A.Staged (fun k => (f k).val) := by
  let g := fun k i => (A.basis k).repr (f k) i • (A.basis k i).val
  have e : (fun k => (f k).val) = fun k => ∑ i, g k i := by
    funext k
    exact (show ∑ i, g k i = (f k).val by
      simpa only [g,Submodule.coe_sum,Submodule.coe_smul_of_tower] using
        congrArg Subtype.val ((A.basis k).sum_repr (f k))).symm
  rw [e]
  exact sum g fun i => (lane i).scale (h i)

theorem congr (hf : A.Staged f) (hg : ∀ k, g k ∈ Maps U V) (e : f =ᶠ[atTop] g) :
    A.Staged g := by
  apply of_coeff (fun k => ⟨g k,hg k⟩)
  intro i
  apply (hf.coeff i).congr
  filter_upwards [e] with k hk
  exact congrArg (fun m => (A.basis k).repr m i) (Subtype.ext hk)
end Prism.Staged
end LeanK6.Power.Half.Double
