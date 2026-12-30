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

public import LeanK6.Rigidity.PeriodMaps.OrderedChamber
public import LeanK6.ColoredSpheres.RelativeHomology.High
public import LeanK6.ColoredSpheres.RelativeHomology.Spanned
public import LeanK6.ColoredSpheres.RelativeHomology.Concentrated

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 5500
set_option synthInstance.maxHeartbeats 130000
set_option maxRecDepth 5200

/-! §§3.4 and 4.4. A homogeneous chamber uses only the corresponding
multidegree of the Hochschild comparison. The chains are those of the
ordinary algebra of disk braid coinvariants. -/
noncomputable section
open Module LinearMap
namespace LeanK6.PeriodMaps.Canonical
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open Unpack Selection LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar

universe u v w
variable {k : Type u} {J : Type v} [Field k] [CharZero k] [Ring J] [HopfAlgebra k J]
  {I : Type w} [Fintype I] [DecidableEq I] (C : I → Label k J) (T : Crossing k J)
local notation "B" => DiskAlg C T
variable (R : Type (max u w)) [CommRing R] [Algebra k R] [Algebra R (DiskAlg C T)]
  [IsScalarTower k R (DiskAlg C T)] (α : I → ℕ)

/-- Homogeneous extension of the positive-slot chamber functional by zero. -/
def Weight (ξ : Module.Dual k (Payload k B 3)) : Prop :=
  ∀ t z, ξ (applyAll (scale C T t) 3 z) = RibbonOperators.weight t α • ξ z

theorem weight_projection (ξ : Module.Dual k (Payload k B 3)) (hξ : Weight C T α ξ)
    (z : Chains k B 3) :
    ξ (unpack k B 2 (Selection.take (chains C T 2) α z)) = ξ (unpack k B 2 z) := by
  let F := ξ.comp (unpack k B 2).toLinearMap
  let S := fun t : I → k => RibbonOperators.weight t α • (LinearMap.id : Module.End k k)
  have natural : ∀ t x, F (chains C T 2 t x) = S t (F x) := by
    intro t x
    obtain ⟨x, rfl⟩ := (Unpack.pack k B 2).surjective x
    change ξ (unpack k B 2 (synchronized (scale C T t) 2 (Unpack.pack k B 2 x))) =
      RibbonOperators.weight t α • ξ (unpack k B 2 (Unpack.pack k B 2 x))
    rw [synchronized_pack]
    simp only [Unpack.pack, LinearEquiv.apply_symm_apply]
    exact hξ t x
  exact (Spanned.natural _ α (spanned_chains C T 2) S F natural z).trans
    (take_eq S α (F z) (fun _ => rfl))

theorem chamber_kills_cycles (ch : Chamber (b₃ k B) (b₄ k B) (centralTensors k B R))
    (hξ : Weight C T α ch.ξ)
    (hh : ∀ z : Chains k B 3, concentrated C T α z →
      tens k B (differential k B 3) z = 0 → Covered k B R z) :
    ker (b₃ k B) ≤ ker ch.ξ := by
  intro z hz
  let z' := Selection.take (chains C T 2) α (Unpack.pack k B 2 z)
  have hp : concentrated C T α z' := take_mem (chains C T 2) α _
  have hc : tens k B (differential k B 3) z' = 0 := by
    exact (take_boundary C T α 1 (Unpack.pack k B 2 z)).trans (by
      rw [(cycle_iff k B z).mp (mem_ker.mp hz), map_zero])
  have h : unpack k B 2 z' ∈ centralTensors k B R ⊔ range (b₄ k B) := by
    apply (covered_iff k B R _).mp
    rw [Unpack.pack, LinearEquiv.symm_apply_apply]
    exact hh z' hp hc
  have he : ch.ξ (unpack k B 2 z') = 0 :=
    mem_ker.mp ((sup_le ch.on_invariants ch.closed) h)
  have ev : ch.ξ (unpack k B 2 z') = ch.ξ z :=
    (weight_projection C T α ch.ξ hξ (Unpack.pack k B 2 z)).trans
      (congrArg ch.ξ ((unpack k B 2).apply_symm_apply z))
  exact mem_ker.mpr (ev.symm.trans he)

variable {E G : Type*} [AddCommGroup E] [Module k E] [Group G]

theorem slice_of_cycles {b c d : Type*} [AddCommGroup b] [Module k b]
    [AddCommGroup c] [Module k c] [AddCommGroup d] [Module k d]
    {b₃ : c →ₗ[k] b} {b₄ : d →ₗ[k] c} {R₃ : Submodule k c}
    {ch : Chamber b₃ b₄ R₃} {q : Period k G E}
    (sl : Slice ch q) (h : ker b₃ ≤ ker ch.ξ) :
    q.Principal := by
  obtain ⟨z, hz⟩ := four_point_principal sl.p sl.g₀ sl.g₁ sl.rot sl.gen sl.mark
    b₃ b₄ (ker ch.ξ) ch.ξ (h.trans le_sup_left) le_rfl ch.closed
    ch.H₂ ch.H₃ ch.proj ch.inv ch.compat sl.i sl.ea sl.bc sl.ab sl.ce sl.faces
    sl.b₀ sl.b₁ sl.inertia₀ sl.inertia₁
  refine ⟨sl.j z + sl.offset, ?_⟩
  intro g
  rw [sl.class_eq, hz, map_sub, sl.transport, map_add]
  abel

theorem principal_of_degree {r n : ℕ} [NeZero r] {S : Subgroup G} [Finite (G ⧸ S)]
    {q : Period k G E}
    (u : OrderedChamber r n S q (b₃ k B) (b₄ k B) (centralTensors k B R))
    (hξ : Weight C T α u.ch.ξ)
    (hh : ∀ z : Chains k B 3, concentrated C T α z →
      tens k B (differential k B 3) z = 0 → Covered k B R z) :
    q.Principal := by
  have h := chamber_kills_cycles C T R α u.ch hξ hh
  apply q.finite_index S
  apply Period.principal_of_surjective _ u.ordered.toMonoidHom u.ordered.surjective
  rw [u.identify]
  exact u.tree.principal (fun i hi => slice_of_cycles (u.four i hi) h) u.root

end LeanK6.PeriodMaps.Canonical
end
