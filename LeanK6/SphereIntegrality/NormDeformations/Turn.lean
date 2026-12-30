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
public import LeanK6.SphereIntegrality.NormDeformations.Separate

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
open scoped RealInnerProductSpace
open Complex
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type} [Fintype ι] {P δ η : ℝ} {α g : ι → Covec E}

def PairControl (δ η : ℝ) (α g : ι → Covec E) : Prop :=
  ∀ i j, ∃ c : ℝ, 0 ≤ c ∧ ‖(g i-g j)-c • bend δ (α i-α j)‖ ≤
    (η+c*δ/16)*‖α i-α j‖

theorem PairControl.direction (p : 0 < P) (d : 0 < δ) (d' : δ ≤ 1) (u : 0 ≤ η)
    (h : PairControl δ η α g) (inj : Function.Injective α) (r : ι → ℝ)
    (v : ℂ) (t : ‖v‖ * freq P * η ≤ δ/16) :
    ∃ e : E × ℂ, ⟪v,e.2⟫ = 0 ∧ (v = 0 → e.2 = 0) ∧
      Function.Injective (fun i => tilted P v (r i) (α i) (g i) e) := by
  let L := fun i => tilted P v (r i) (α i) (g i)
  let Q := fun x : E × ℂ => ⟪v,x.2⟫ = 0 ∧ (v = 0 → x.2 = 0)
  suffices m : ∃ e, Q e ∧ Function.Injective (fun i => L i e) by
    obtain ⟨e,⟨a,b⟩,i⟩ := m
    exact ⟨e,a,b,i⟩
  refine common_direction L Q (by simp [Q]) ?_ ?_
  · rintro a b ⟨ha,ka⟩ ⟨hb,kb⟩ x
    constructor
    · change ⟪v,a.2+x • b.2⟫ = 0
      rw [inner_add_right,real_inner_smul_right,ha,hb,mul_zero,zero_add]
    intro e
    change a.2+x • b.2 = 0
    rw [ka e,kb e,smul_zero,add_zero]
  intro i j ne
  by_contra! eq
  have k : ⟪v,I*v⟫ = 0 := by linarith [skew v v,real_inner_comm v (I*v)]
  have s := eq (0,I*v) ⟨k,fun e => by simp [e]⟩
  simp only [L,tilted_apply,map_zero,mul_zero,zero_add] at s
  have z : ⟪v,velocity P (r i)⟫ = ⟪v,velocity P (r j)⟫ := by rw [swivel,swivel,s]
  have b := abs_real_inner_le_norm v (velocity P (r j))
  rw [velocity_norm p] at b
  obtain ⟨c,c₀,l⟩ := h i j
  apply pair_separates (sub_ne_zero.mpr (inj.ne ne)) d d' c₀ u
    ((mul_le_mul_of_nonneg_right b u).trans t) l
  intro x
  have a := eq (x,0) (by simp [Q])
  simp only [L,tilted_apply,inner_zero_left,add_zero,z] at a
  change α i x - α j x + _ * (g i x - g j x) = 0
  linarith

end Tilt
end SphereIntegrality
end
