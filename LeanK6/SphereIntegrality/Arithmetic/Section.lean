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

public import LeanK6.SphereIntegrality.Arithmetic.ContinuousDeterminant

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
The split arithmetic fundamental group and specialization. With a possibly nontrivial
kernel of geometric specialization, a single Frobenius equation suffices.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Module Prof
variable {G Δ V : Type*} [Group G] [Group Δ] [TopologicalSpace G] [TopologicalSpace Δ]
  [AddCommGroup V] [Module ℂ V]

def oneStep : Hat := iota Cyclic (Multiplicative.ofAdd 1)

structure Split (G Δ : Type*) [Group G] [Group Δ] [TopologicalSpace G]
    [TopologicalSpace Δ] (A : MulAut G) where
  geo : G →* Δ
  sec : Hat →* Δ
  deg : Δ →* Hat
  trivial : ∀ g, deg (geo g) = 1
  right : ∀ z, deg (sec z) = z
  onto : ∀ d, ∃ g, geo g * sec (deg d) = d
  cg : Continuous geo
  cs : Continuous sec
  frob : ∀ g, sec oneStep * geo g = geo (A g) * sec oneStep

namespace Split
variable {A : MulAut G} (S : Split G Δ A)

def normal : Subgroup (MulAut G × Δ) where
  carrier := {z | ∀ g, z.2 * S.geo g = S.geo (z.1 g) * z.2}
  one_mem' := by intro g; exact (one_mul _).trans (mul_one _).symm
  mul_mem' := by
    rintro ⟨B,u⟩ ⟨C,v⟩ hb hc g
    change ∀ g, u * S.geo g = S.geo (B g) * u at hb
    change ∀ g, v * S.geo g = S.geo (C g) * v at hc
    change u * v * S.geo g = S.geo (B (C g)) * (u * v)
    rw [mul_assoc,hc,← mul_assoc,hb,mul_assoc]
  inv_mem' := by
    rintro ⟨B,u⟩ hb g
    change ∀ g, u * S.geo g = S.geo (B g) * u at hb
    change u⁻¹ * S.geo g = S.geo (B.symm g) * u⁻¹
    rw [inv_mul_eq_iff_eq_mul,← mul_assoc,hb,MulEquiv.apply_symm_apply,mul_inv_cancel_right]

theorem commute (n : Cyclic) (g : G) :
    S.sec (iota Cyclic n) * S.geo g = S.geo ((A ^ n.toAdd) g) * S.sec (iota Cyclic n) := by
  have mem : (A,S.sec oneStep) ∈ S.normal := S.frob
  have eq : (A,S.sec oneStep)^n.toAdd = (A^n.toAdd,(S.sec oneStep)^n.toAdd) := Prod.ext
    (map_zpow (MonoidHom.fst _ _) (A,S.sec oneStep) n.toAdd)
    (map_zpow (MonoidHom.snd _ _) (A,S.sec oneStep) n.toAdd)
  have he := S.normal.zpow_mem mem n.toAdd
  have en : (Multiplicative.ofAdd (1 : ℤ)) ^ n.toAdd = n := by
    apply Multiplicative.toAdd.injective
    change n.toAdd • (1 : ℤ) = n.toAdd
    simp
  rw [eq,← map_zpow,oneStep,← map_zpow,en] at he
  exact he g

def coord (d : Δ) : G := (S.onto d).choose

theorem coord_eq (d : Δ) : S.geo (S.coord d) * S.sec (S.deg d) = d :=
  (S.onto d).choose_spec

def point (z : G × Hat) := S.geo z.1 * S.sec z.2

theorem quotient [CompactSpace G] [T2Space Δ] [IsTopologicalGroup Δ] :
    Topology.IsQuotientMap S.point := by
  have c : Continuous S.point := (S.cg.comp continuous_fst).mul (S.cs.comp continuous_snd)
  exact c.isClosedMap.isQuotientMap c (fun d => ⟨(S.coord d,S.deg d),S.coord_eq d⟩)

variable (ρ : G →* End ℂ V) (R : Hat →* End ℂ V)

def value (d : Δ) := ρ (S.coord d) * R (S.deg d)

theorem value_eq (h : S.geo.ker ≤ ρ.ker) (g : G) (z : Hat) :
    S.value ρ R (S.geo g * S.sec z) = ρ g * R z := by
  have eq : S.deg (S.geo g * S.sec z) = z := by rw [map_mul,S.trivial,one_mul,S.right]
  have e := S.coord_eq (S.geo g * S.sec z)
  rw [eq,mul_right_cancel_iff] at e
  have k : g⁻¹ * S.coord (S.geo g * S.sec z) ∈ S.geo.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel]
  have j := MonoidHom.mem_ker.mp (h k)
  rw [map_mul] at j
  have jj := congrArg (fun B => ρ g * B) j
  rw [← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul,mul_one] at jj
  rw [value,eq,jj]

end Split
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
