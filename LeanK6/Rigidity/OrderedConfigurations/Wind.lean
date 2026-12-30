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

public import LeanK6.Rigidity.OrderedConfigurations.Powers

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 6200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Ordered
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo SphericalChart
open LeanK6.PeriodMaps.Puncture.Forget
open scoped Classical

variable {m n r : ℕ}

open LeanK6.PeriodMaps.Spheres

def punctured (u : Disk n) : ordered n :=
  ⟨u * twist n 0 (n-1) * u⁻¹,orderedNormal.conj_mem _ (twist_pure _ _ _) _⟩

def last (n : ℕ) (h : 1 ≤ n) : Fin n := ⟨n-1,by omega⟩

theorem shift_omit (c u : Disk n) : conjPure c (punctured u) = punctured (c*u) := by
  apply Subtype.ext
  change c * (u * twist n 0 (n-1) * u⁻¹) * c⁻¹ =
    c*u * twist n 0 (n-1) * (c*u)⁻¹
  group

theorem shift_middle (c : Disk n) : conjPure c (middle n) = middle n := by
  apply Subtype.ext
  change c * twist n 0 n * c⁻¹ = twist n 0 n
  rw [← (full_central _).eq,mul_inv_cancel_right]

theorem winds_middle {i j : Fin n} (h : i ≠ j) :
    (wind n (middle n)).toAdd i j = 1 := by
  change (windings n (twist n 0 n)).left.toAdd i j = _
  rw [wind_twist (by omega),block,ite_eq_left (by omega)]

theorem winds_omit (u : Disk n) (hn : 1 ≤ n) {i j : Fin n} (h : i ≠ j) :
    (wind n (punctured u)).toAdd i j =
      if i = positions n u (last n hn) ∨ j = positions n u (last n hn) then 0 else 1 := by
  let v : ordered n := ⟨twist n 0 (n-1),twist_pure _ _ _⟩
  have e : wind n (punctured u) = relabel n (positions n u) (wind n v) :=
    (wind_conj u v).trans (by rw [windings_right])
  rw [e]
  let π := positions n u
  change (windings n (twist n 0 (n-1))).left.toAdd (π⁻¹ i) (π⁻¹ j) = _
  rw [wind_twist (by omega),block]
  have e₁ : i = π (last n hn) ↔ (π⁻¹ i).val = n-1 :=
    Equiv.Perm.inv_eq_iff_eq.symm.trans Fin.ext_iff
  have e₂ : j = π (last n hn) ↔ (π⁻¹ j).val = n-1 :=
    Equiv.Perm.inv_eq_iff_eq.symm.trans Fin.ext_iff
  have ne : (π⁻¹ i).val ≠ (π⁻¹ j).val := fun v => h ((π⁻¹).injective (Fin.ext v))
  change _ = if i = π (last n hn) ∨ j = π (last n hn) then 0 else 1
  simp only [e₁,e₂]
  split_ifs <;> first | rfl | omega

theorem omit_at_last (u : Disk (m+1)) (hm : 1 ≤ m) :
    omitLast m (punctured u) =
      if positions (m+1) u (Fin.last m) = Fin.last m then middle m else (middle m)⁻¹ := by
  apply Subtype.ext
  rw [omit_val]
  change carry (u * twist (m+1) 0 ((m+1)-1) * u⁻¹) _ = _
  rw [Nat.add_sub_cancel,conjugate_full hm]
  split_ifs <;> rfl

def Rigid (x : Motion n) : Prop :=
  x.1 = (middle n)⁻¹ ∧ ∀ j, (x.2 j).toAdd = 1

def Pole (hn : 1 ≤ n) (x : Motion n) : Prop :=
  ∃ u : Disk n, x.1 = (punctured u)⁻¹ * middle n ∧
    ∀ j, (x.2 j).toAdd = if j = positions n u (last n hn) then -2 else 0

theorem rigid_conj (c : Disk n) {x : Motion n} (h : Rigid x) : Rigid (conjMotion c x) := by
  refine ⟨?_,fun j => h.2 _⟩
  change conjPure c x.1 = _
  rw [h.1,map_inv,shift_middle]

theorem pole_conj (c : Disk n) {x : Motion n} {hn : 1 ≤ n} (h : Pole hn x) :
    Pole hn (conjMotion c x) := by
  obtain ⟨u,h,k⟩ := h
  refine ⟨c*u,?_,?_⟩
  · change conjPure c x.1 = _
    rw [h,map_mul,map_inv,shift_omit,shift_middle]
  · intro j
    change (x.2 ((positions n c).symm j)).toAdd = _
    simp only [k,map_mul,Equiv.Perm.mul_apply,Equiv.symm_apply_eq]

end LeanK6.Divisibility.Ordered
end

