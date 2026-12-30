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

public import LeanK6.Divisibility.ProductActions.Curtain
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.TraceBounds.Stage.Curtain
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ultra
open LeanK6.TraceBounds.External
variable {K H V B ι : Type} [Field K] [CharZero K] [Ring H] [Algebra K H]
  [Fintype ι] [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]

/-- Choose a section in the category of representations. By the perfect trace
pairing, postcomposition with `q` is dual to precomposition with `q`. The
given vector-space section makes the latter injective. -/
theorem section_good (b : Basis ι K H) {t : Table ι} (hb : Fits b t)
    {n : ℕ} {d : Fin n → ℕ} (e : H ≃ₐ[K] SplitAlg K d)
    (A : Action t K V) (C : Action t K B) (q : Matrix B V K) (j : Matrix V B K)
    (hq : q ∈ arrows A C) (hj : q*j=1) :
    ∃ J : Matrix V B K, J ∈ arrows C A ∧ q*J=1 := by
  let L : arrows C A →ₗ[K] arrows C C :=
    { toFun := fun f => ⟨q * f.val, arrows.comp hq f.property⟩
      map_add' := fun f g => Subtype.ext (Matrix.mul_add q f.val g.val)
      map_smul' := fun c f => Subtype.ext (Matrix.mul_smul q c f.val) }
  obtain ⟨P,hP⟩ := tracePerfect b hb e C C
  obtain ⟨T,hT⟩ := tracePerfect b hb e C A
  let pre : arrows C C → arrows A C :=
    fun g => ⟨g.val * q, arrows.comp g.property hq⟩
  have dual (g : arrows C C) : L.dualMap (P g) = T (pre g) := by
    apply LinearMap.ext
    intro f
    change P g (L f) = T (pre g) f
    rw [hP,hT]
    exact congrArg Matrix.trace (Matrix.mul_assoc g.val q f.val).symm
  have onto : Function.Surjective L := by
    apply LinearMap.dualMap_injective_iff.mp
    intro x y
    obtain ⟨u,rfl⟩ := P.surjective x
    obtain ⟨v,rfl⟩ := P.surjective y
    rw [dual,dual]
    intro h
    have eq : u.val * q = v.val * q := congrArg Subtype.val (T.injective h)
    apply congrArg P
    apply Subtype.ext
    simpa only [Matrix.mul_assoc,hj,Matrix.mul_one] using congrArg (· * j) eq
  obtain ⟨f,hf⟩ := onto ⟨1,arrows.ident C⟩
  exact ⟨f.val,f.property,congrArg Subtype.val hf⟩

end LeanK6.TraceBounds.Stage.Curtain

namespace LeanK6.TraceBounds.Stage
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ultra

variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra (Local p) H]
  {n : ℕ} {d : Fin n → ℕ} {B : Type} [Fintype B] [DecidableEq B]
local notation "K" => Local p

theorem curtain (b : Basis ι K H) (hb : Fits b t) (e : H ≃ₐ[K] SplitAlg K d)
    (C : Action t K B) :
    ∃ W : Tag b hb, ∃ (q : Matrix B W.V K) (j : Matrix W.V B K),
      LeanK6.Flag.TensorSlots.State.good W.act C q ∧ LeanK6.Flag.TensorSlots.State.good C W.act j ∧ q*j=1 := by
  let eB := (Fintype.equivFin B).symm
  let W : Tag (p:=p) b hb := ⟨Curtain.coverObj b hb (Fintype.card B),Form.sum (fun _ => .atom _)⟩
  let q := Curtain.projection b C eB
  have hq : LeanK6.Flag.TensorSlots.State.good W.act C q := Curtain.projection_good b hb C eB
  have hJ := Curtain.projection_sec b hb C eB
  obtain ⟨j,hj,heq⟩ := Curtain.section_good b hb e W.act C q ((Curtain.sectionRaw (t:=t) eB : Matrix W.V B K)) hq hJ
  exact ⟨W,q,j,hq,hj,heq⟩


end LeanK6.TraceBounds.Stage
