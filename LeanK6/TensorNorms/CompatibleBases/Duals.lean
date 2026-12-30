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

public import LeanK6.TensorNorms.CompatibleBases.Weights
public import LeanK6.TensorNorms.CompatibleBases.Transpose
public import LeanK6.TensorNorms.SimpleObjects.Marked

/-! # Simultaneous normalization of the unit and dual comparisons -/
@[expose] public section
noncomputable section
namespace LeanK6.Simple.Data
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.Ribbon LeanK6.Exhaust LeanK6.Tower Module Matrix Filter
open LeanK6.IntegralTensors.Orbit
open scoped Kronecker
open LeanK6.Flag.TensorSlots

attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

variable {p : ℕ} [Fact p.Prime] {H ι S : Type} [Ring H] [HopfAlgebra (PadicAlgCl p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (PadicAlgCl p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H))}
    [Fintype S] [DecidableEq S] (T : Data b hb hs S) {N : ℕ} (G : ℕ → T.Stage)

local notation "k" => PadicAlgCl p


variable {T G} (D : T.Good N G) (hN : N ≠ 0)

include D in
theorem unit_dual {s : ℕ → kˣ} (h : T.Scaled G (.atom T.e) .unit T.eta s) :
    T.dualScale G T.e T.e (s * s) := by
  let I : Iso (T.X .unit) (T.X (.dual .unit)) :=
    ⟨(1 : Matrix Unit Unit k),(1 : Matrix Unit Unit k),T.legal .dunitInv,T.legal .dunit,
      Matrix.one_mul _,Matrix.one_mul _⟩
  let J : Iso (T.X (.dual .unit)) (T.X (.dual (.atom T.e))) :=
    ⟨T.eta.fᵀ,T.eta.gᵀ,transpose_maps b hb hs T.eta.hf,transpose_maps b hb hs T.eta.hg,
      by simpa only [Matrix.transpose_mul,Matrix.transpose_one] using! congrArg Matrix.transpose T.eta.gf,
      by simpa only [Matrix.transpose_mul,Matrix.transpose_one] using! congrArg Matrix.transpose T.eta.fg⟩
  let q := (T.eta.trans I).trans J
  have hq : T.Scaled G (.atom T.e) (.dual (.atom T.e)) q (s * s) := by
    constructor
    · refine (Bound.comp D (Bound.transpose D h.forward)
        (Bound.comp D D.dunitInv.bound h.forward)).congr fun n => ?_
      change _ = ((s n : k) * (s n : k)) • (T.eoutᵀ * ((1 : Matrix Unit Unit k) * T.eout))
      rw [transpose_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul] <;> rfl
    · refine (Bound.comp D (Bound.comp D h.backward D.dunit.bound)
        (Bound.transpose D h.backward)).congr fun n => ?_
      change _ = (↑((s n * s n)⁻¹) : k) • ((T.ein * (1 : Matrix Unit Unit k)) * T.einᵀ)
      rw [transpose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
        _root_.mul_inv_rev,Units.val_mul] <;> rfl
  exact fun q' => hq.unique_label q'

include D hN in
theorem weights : ∃ z, T.Weights G z := by
  obtain ⟨t,ht⟩ := generator (v := .unit) D hN T.eta
  have hu : T.dualScale G T.e (T.star T.e) (t * t) := by
    rw [T.star_unit]
    exact unit_dual D ht
  have hex (a : S) : ∃ s, T.dualScale G a (T.star a) s := by
    obtain ⟨s,h⟩ := generator (v := .dual (.atom a)) D hN (T.q a)
    exact ⟨s,fun q => h.unique_label q⟩
  have hop (a : S) (s : ℕ → kˣ) (h : T.dualScale G a (T.star a) s) :
      T.dualScale G (T.star a) (T.star (T.star a)) s := by
    rw [T.star_star]
    exact fun q' => (Scaled.opposite D (h (T.q a))).unique_label q'
  obtain ⟨z,hz,hd⟩ := factor_scales T.star T.star_star T.e T.star_unit
    (fun a => T.dualScale G a (T.star a)) hex hop t hu
  exact ⟨z,⟨hz.symm ▸ ht,hd⟩⟩

end LeanK6.Simple.Data
