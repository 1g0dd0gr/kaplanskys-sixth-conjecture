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

public import LeanK6.ColoredSpheres.RelativeHomology.Meridians

@[expose] public section

/-! Peripheral and cohomological hypotheses of §4.6 on any single
simple summand, before extension of the coefficient field. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
open Module Constituent Crossing
set_option maxHeartbeats 1050000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 160000

variable {Γ K V : Type*} [Group Γ] [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {s : Set Γ} {r : ℕ} [NeZero r]
    (H : Subgroup Γ) [H.Normal] [Finite (Γ ⧸ H)]

variable (N : Subgroup Γ) [N.Normal]
    (rels : N ≤ Subgroup.normalClosure ((fun t => t ^ r) '' s))
    (ord : ∀ t ∈ s, t ^ r ∈ N)
    (ψ : (Γ ⧸ N) →* End K V)
    (rigid : Rigid (Adjoint.dualAction (Adjoint.conjAction ψ)))
    (ordered : ((ordinary (ψ.comp (QuotientGroup.mk' N))).pull H.subtype).SplitAction)

include rels ord rigid ordered

theorem simple_peripheral (w : Simple (ψ.comp (QuotientGroup.mk' N))) :
    (∀ t : s, w.act (t.val^r) = 1) ∧
    (∀ i, (Set.range (w.act.comp (meridian s i))).Finite) ∧
    Cochain.localKernel (Adjoint.adj w.act) (axes (fun _ : s => 1) (meridian s)) = ⊥ := by
  let θ := ψ.comp (QuotientGroup.mk' N)
  have semi : (ordinary θ).SplitAction := Period.split_of_finite_index _ H ordered
  obtain ⟨sp⟩ := splits semi w
  have powers (t : s) : w.act (t.val^r) = 1 := by
    rw [map_pow]
    apply sp.power
    rw [← map_pow]
    change ψ (↑(t.val ^ r) : Γ ⧸ N) = 1
    rw [(QuotientGroup.eq_one_iff _).mpr (ord t.val t.property), map_one]
  have lift (i : s) (j : Fin 1) : Lift θ (meridian s i (axis j)) := by
    obtain ⟨B,m,fin,hm,hc,hB,hf⟩ := meridian_disk s i j
    exact ⟨B,m,fin,hm,hc,fun t ht => peripheral_torsion s r (NeZero.ne r) N ord ψ t (hB ht),hf⟩
  have fin (i : s) : (Set.range (w.act.comp (meridian s i))).Finite := by
    obtain ⟨_,_,_,_,_,_,f,_⟩ := common_cover sp (meridian s i) (lift i)
    exact f
  have van := meridians_zero s r N rels ord ψ sp rigid (fun _ : s => 1) (meridian s)
    lift (meridian_sees s)
  exact ⟨powers, fin, van⟩

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
