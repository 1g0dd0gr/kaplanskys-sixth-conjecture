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
public import LeanK6.SphereIntegrality.LocalDecompositions.Pullback
public import Mathlib.LinearAlgebra.Trace

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open Module HarmonicMaps Finset
namespace Pieces
variable {K W ι κ : Type} [NormedField K] [AddCommGroup W] [Module K W]
    [Fintype ι] [Fintype κ] {D Q : Pieces K W ι} {B : Pieces K W κ}

def mass (D : Pieces K W ι) (i : ι) : ℕ := finrank K (D.space i)

theorem move_mass (D : Pieces K W ι) (L : W ≃ₗ[K] W) (i : ι) : (D.move L).mass i = D.mass i := by
  have e : (D.move L).space i = (D.space i).map L.toLinearMap := by
    ext u
    obtain ⟨v,rfl⟩ := L.surjective u
    rw [move_mem,Submodule.mem_map]
    exact ⟨fun h => ⟨v,h,rfl⟩,fun ⟨w,h,q⟩ => (L.injective q) ▸ h⟩
  rw [mass,e,mass]
  exact (L.submoduleMap _).finrank_eq.symm

theorem Matches.mass_eq [IsUltrametricDist K] {n : ℕ} {N : Bld K W n}
    (e : D.Matches Q N) (i : ι) : D.mass i = Q.mass i := by
  have t := move_join (D := D) (Q := Q) e.equiv fun _ => rfl
  exact (D.move_mass e.equiv i).symm.trans (by rw [t])

variable [FiniteDimensional K W]

theorem Full.pos (h : D.Full) (i : ι) : 0 < D.mass i := by
  obtain ⟨a,m,e⟩ := h i
  exact (finrank_pos_iff_of_free _ _).mpr ⟨⟨⟨a,m⟩,0,fun q => e (congrArg Subtype.val q)⟩⟩

theorem full_of_pos (h : ∀ i, 0 < D.mass i) : D.Full := by
  intro i
  have := (finrank_pos_iff_of_free K (D.space i)).mp (h i)
  obtain ⟨x,e⟩ := exists_ne (0 : D.space i)
  exact ⟨x,x.2,fun q => e (Subtype.ext q)⟩

theorem trace_index (D : Pieces K W ι) (i : ι) :
    LinearMap.trace K W (D.atIndex i) = (D.mass i : K) :=
  (show LinearMap.IsProj (D.space i) (D.atIndex i) from
    ⟨D.mem i,fun _ => D.fixed⟩).trace

variable [CharZero K]

theorem mass_total (D : Pieces K W ι) : ∑ i, D.mass i = finrank K W := by
  have e : ∑ i, D.atIndex i = LinearMap.id := by
    ext x
    rw [LinearMap.sum_apply,D.total,LinearMap.id_apply]
  apply Nat.cast_injective (R := K)
  rw [Nat.cast_sum,← LinearMap.trace_id,← e,map_sum]
  simp only [D.trace_index]

theorem Full.card (h : D.Full) : Fintype.card ι ≤ finrank K W := by
  rw [← D.mass_total]
  simpa using sum_le_sum (s := univ) (fun i _ => (show 1 ≤ D.mass i from h.pos i))

theorem mass_group [DecidableEq ι] (B : Pieces K W κ) (f : κ → ι) (i : ι) :
    (B.group f).mass i = ∑ k ∈ univ.filter (fun j => f j = i), B.mass k := by
  apply Nat.cast_injective (R := K)
  rw [← trace_index,Nat.cast_sum]
  change LinearMap.trace K W (B.combine f i) = _
  rw [combine,map_sum]
  simp only [B.trace_index]

theorem Refines.mass_eq [IsUltrametricDist K] [DecidableEq ι] {n : ℕ} {N : Bld K W n}
    {f : κ → ι} (h : B.Refines D N f) (b : B.Ortho N) (d : D.Ortho N) (i : ι) :
    D.mass i = ∑ k ∈ univ.filter (fun j => f j = i), B.mass k :=
  ((h.matches b d).mass_eq i).symm.trans (B.mass_group f i)

end Pieces

end Tilt
end SphereIntegrality
end
