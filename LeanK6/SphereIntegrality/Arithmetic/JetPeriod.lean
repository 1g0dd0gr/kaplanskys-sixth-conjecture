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

public import LeanK6.SphereIntegrality.Arithmetic.RelRigidity

@[expose] public section

section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Linear spaces of deformations preserving specified relators.
All continuities below use the coefficient topology at σ. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

namespace Jet
open Module Prof
variable {I G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  (ρ : G →* End ℂ V) (u : I → G)

def Raw : Submodule ℂ (G → End ℂ V) where
  carrier := {b | Differential ρ b ∧ ∀ i, b (u i) = 0}
  zero_mem' := by exact ⟨by intro g h; simp,fun _ => rfl⟩
  add_mem' := by
    intro b d hb hd
    refine ⟨?_,fun i => by rw [Pi.add_apply,hb.2,hd.2,zero_add]⟩
    intro g h
    simp only [Pi.add_apply,hb.1 g h,hd.1 g h,add_mul,mul_add]
    abel
  smul_mem' := by
    intro a b hb
    refine ⟨?_,fun i => by rw [Pi.smul_apply,hb.2,smul_zero]⟩
    intro g h
    simp only [Pi.smul_apply,hb.1 g h,smul_add,smul_mul_assoc,mul_smul_comm]

def Inner : Submodule ℂ (Raw ρ u) where
  carrier := {b | ∃ W : End ℂ V, ∀ g, b.val g = W * ρ g - ρ g * W}
  zero_mem' := ⟨0,by intro g; simp⟩
  add_mem' := by
    rintro b d ⟨W,h⟩ ⟨T,e⟩
    refine ⟨W+T,fun g => ?_⟩
    change b.val g + d.val g = _
    rw [h,e,add_mul,mul_add]
    abel
  smul_mem' := by
    rintro a b ⟨W,h⟩
    refine ⟨a • W,fun g => ?_⟩
    change a • b.val g = _
    rw [h,smul_sub,smul_mul_assoc,mul_smul_comm]

variable [TopologicalSpace G] {l : ℕ} [Fact l.Prime] (σ : ℂ ≃+* PadicAlgCl l)

def Smooth : Submodule ℂ (Raw ρ u) where
  carrier := {b | ∀ (v : V) (f : Dual ℂ V), Continuous (fun g => σ (f (b.val g v)))}
  zero_mem' := by intro v f; simp; exact continuous_const
  add_mem' := by
    intro b d hb hd v f
    change Continuous (fun g => σ (f ((b.val g + d.val g) v)))
    simp only [LinearMap.add_apply,map_add]
    exact (hb v f).add (hd v f)
  smul_mem' := by
    intro a b hb v f
    change Continuous (fun g => σ (f ((a • b.val g) v)))
    simp only [LinearMap.smul_apply,map_smul,smul_eq_mul,map_mul]
    exact continuous_const.mul (hb v f)

theorem smooth_iff (c : Lisse σ ρ) (b : Raw ρ u) :
    b ∈ Smooth ρ u σ ↔ Lisse σ (block ρ b.val b.property.1) := by
  constructor
  · rintro h ⟨x,y⟩ f
    let a := f.comp (LinearMap.inl ℂ V V)
    let d := f.comp (LinearMap.inr ℂ V V)
    have eq (v w : V) : f (v,w) = a v + d w := by
      have h : (v,w) = (v,(0 : V)) + (0,w) := by simp
      rw [h, map_add]; rfl
    simp only [block_apply,eq,map_add]
    exact ((c x a).add (h y a)).add (c y d)
  intro h v f
  have cc := h (0,v) (f.comp (LinearMap.fst ℂ V V))
  simpa only [block_apply,map_zero,zero_add,LinearMap.comp_apply,LinearMap.fst_apply] using cc

end Jet
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
end

section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! The class of a deformation preserving the m-th powers of the
specified meridians, in parabolic H¹ for the trace-zero adjoint.
Finite index generation implies trace zero without fixing a determinant
in the definition of the deformation space. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

namespace Jet
open Module Prof Constituent Crossing Adjoint Cochain
variable {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def powers (s : Set Γ) (m : ℕ) (t : s) := t.val^m

structure PeriodClasses (τ : Γ →* End ℂ V) (s : Set Γ) (m : ℕ) where
  H : Subgroup Γ
  [normal : H.Normal]
  [finite : Finite (Γ ⧸ H)]
  generated : Subgroup.closure s = H
  pos : 0 < m
  identity : ∀ t : s, τ (powers s m t) = 1

namespace PeriodClasses
variable {τ : Γ →* End ℂ V} {s : Set Γ} {m : ℕ} (D : PeriodClasses τ s m)
  (b : Raw τ (powers s m))

def cycle : Raw τ (powers s m) →ₗ[ℂ] Z (adj τ) where
  toFun b := ⟨fun g => ⟨b.val g * τ g⁻¹,by
    letI := D.normal
    letI := D.finite
    exact LinearMap.mem_ker.mpr (differential_traceless τ b.val b.property.1 s D.H
      D.generated (fun t ht => ⟨m,D.pos,b.property.2 ⟨t,ht⟩⟩) g)⟩,
      fun g h => Subtype.ext (crossed τ b.val b.property.1 g h)⟩
  map_add' x y := by
    apply Subtype.ext
    funext g
    exact Subtype.ext (add_mul (x.val g) (y.val g) (τ g⁻¹))
  map_smul' c x := by
    apply Subtype.ext
    funext g
    exact Subtype.ext (smul_mul_assoc c (x.val g) (τ g⁻¹))

def period := Cochain.rep _ (D.cycle b)

variable [Nontrivial V]

theorem belongs : Cochain.cls (D.period b) ∈ Parabolic τ s := by
  let p := D.period b
  apply (Cochain.in_localKernel p _).mpr
  rintro ⟨t,j⟩
  letI : NeZero m := ⟨D.pos.ne'⟩
  have h' : ∀ i, (p.pull (meridian s t)).T (axis i) ^ m = 1 := by
    intro i
    change Adjoint.adj τ (meridian s t (axis i)) ^ m = 1
    rw [meridian_axis]
    exact adj_power τ _ _ ((map_pow τ _ _).symm.trans (D.identity t))
  apply (p.pull (meridian s t)).principal_pull (zpowersHom _ (axis j))
  apply (principal_on_axes m _ h').mpr
  rintro _ ⟨i,rfl⟩
  refine ⟨m,D.pos.ne',0,?_⟩
  rw [map_zero,sub_zero]
  apply Subtype.ext
  change b.val (meridian s t (axis i ^ m)) * τ _ = 0
  rw [map_pow,meridian_axis,show b.val (t.val^m) = 0 from b.property.2 t,zero_mul]

def toClass : Raw τ (powers s m) →ₗ[ℂ] Parabolic τ s where
  toFun b := ⟨Cochain.cls (D.period b), D.belongs b⟩
  map_add' x y := by
    apply Subtype.ext
    let q : Cochain.Z (adj τ) → Cochain.H1 (adj τ) := fun z => Submodule.Quotient.mk z
    change q (D.cycle (x+y)) = q (D.cycle x) + q (D.cycle y)
    rw [map_add] <;> rfl
  map_smul' c x := by
    apply Subtype.ext
    let q : Cochain.Z (adj τ) → Cochain.H1 (adj τ) := fun z => Submodule.Quotient.mk z
    change q (D.cycle (c • x)) = c • q (D.cycle x)
    rw [map_smul] <;> rfl

theorem inner_iff : D.toClass b = 0 ↔ b ∈ Inner τ (powers s m) := by
  rw [Subtype.ext_iff]
  change Cochain.cls (D.period b) = 0 ↔ _
  rw [class_zero]
  constructor
  · rintro ⟨A,hA⟩
    refine ⟨A.val,fun g => ?_⟩
    have eq : b.val g * τ g⁻¹ = A.val - τ g * A.val * τ g⁻¹ := congrArg Subtype.val (hA g)
    have eq' := congrArg (fun B => B * τ g) eq
    simpa only [sub_mul,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one] using eq'
  rintro ⟨A,hA⟩
  let S := traceSplit τ
  refine ⟨S.π A,?_⟩
  intro g
  have eq : S.i ((D.period b).b g) = A - conjAction τ g A := by
    change b.val g * τ g⁻¹ = A - τ g * A * τ g⁻¹
    rw [hA,sub_mul,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
  have he := congrArg S.π eq
  rw [S.retract,map_sub,S.proj] at he
  exact he

end PeriodClasses
end Jet
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
end
