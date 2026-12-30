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

public import LeanK6.Rigidity.DiskTransport.Support

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms
open Cochain Canonical Moduli Elliptic Topology Filter
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open scoped CategoryTheory.Prod

namespace Slots

variable {m n n' r : ℕ} [NeZero r] {β β' : ℕ → ℕ} {hm : 2 ≤ m}

theorem motion_resize {D : Type} [Groupoid.{0} D] {hn : 2 ≤ n} {hn' : 2 ≤ n'}
    {h : Cuts β m n} {h' : Cuts β' m n'} (U : Gluing D hm hn (band r h))
    (e : n = n') (w : ∀ a, a ≤ m → β a = β' a)
    {d d' : D} (γ : d ⟶ d') (p : Labelled m r) (P : ℕ → ℕ → Prop)
    (h₀ : U.motion γ p ∈ Supported P n r) :
    (resize (h':=h') (hn':=hn') U e w).motion γ p ∈ Supported P n' r := by
  subst n'
  unfold resize
  rwa [Gluing.motion_change]

variable (hm : 2 ≤ m) (h : Cuts β m n)
  {d d' : Parameters β m r} (γ : d ⟶ d') (p : Labelled m r)

theorem motion_extend (i : ℕ) (hi : i < m) (U : Partial r hm h i hi.le)
    (h₀ : U.motion γ p ∈ Supported (Inside β i) (expand β i m) r) :
    (extend r hm h i hi U).motion γ p ∈ Supported (Inside β (i+1)) (expand β (i+1) m) r := by
  unfold extend
  split
  · rename_i hs
    rw [Gluing.motion_change,Gluing.motion_outer]
    have v : β i < expand β i m := by rw [expand,ite_eq_right (Nat.not_le_of_lt hi)]; omega
    exact next_support h hi ⟨boundary h i hi,v,by omega⟩ h₀ _
  · apply motion_resize
    exact widen (P:=Inside β i) (by
      rintro a b ⟨j,hj,hja,hjb⟩
      exact ⟨j,by omega,hja,hjb⟩) h₀

theorem motion_prefix (hz : β 0 = 0) (i : ℕ) (hi : i ≤ m) :
    (prefixFamily r hm h hz i hi).motion γ p ∈ Supported (Inside β i) (expand β i m) r := by
  induction i with
  | zero =>
    rw [prefixFamily]
    apply motion_resize
    rw [Gluing.motion_change,Gluing.motion_identity]
    exact Subgroup.one_mem _
  | succ j ih =>
    rw [prefixFamily]
    exact motion_extend hm h γ p j hi _ (ih (Nat.le_of_succ_le hi))

theorem motion_complete (hz : β 0 = 0) (last : β (m+1) = n+1) :
    (complete r hm h hz last).motion γ p ∈ Supported (DiskInterval β m) n r := by
  have u := motion_prefix hm h γ p hz m le_rfl
  unfold complete
  split
  · rename_i hs
    rw [Gluing.motion_change,Gluing.motion_inner]
    have e : expand β m m = β m := by rw [expand,ite_eq_left le_rfl]
    have le := h.last
    have two := hm.trans (increasing h m le_rfl).size
    exact last_support hs e last ⟨by unfold size; omega,by omega,by omega⟩ u _
  · apply motion_resize
    exact widen (P:=Inside β m) (by
      rintro a b ⟨j,hj,hja,hjb⟩
      exact Or.inl ⟨j,by omega,hja,hjb⟩) u

end Slots

end LeanK6.Divisibility.RootForms
end
