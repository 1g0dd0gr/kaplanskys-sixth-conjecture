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

public import LeanK6.Rigidity.DiskTransport.Motion
public import LeanK6.Rigidity.BoundaryForms.Product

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

variable {m n s t a r : ℕ} {β : ℕ → ℕ}

def Inside (β : ℕ → ℕ) (i a b : ℕ) : Prop :=
  ∃ j, j < i ∧ β j ≤ a ∧ b ≤ β (j+1)

def Supported (P : ℕ → ℕ → Prop) (n r : ℕ) : Subgroup (Twisted n r) :=
  Subgroup.closure {x | ∃ a b, a < b ∧ b ≤ n ∧ P a b ∧ x = geo r n a b}

theorem supported_geo {P : ℕ → ℕ → Prop} {a b : ℕ}
    (hab : a < b) (hb : b ≤ n) (h : P a b) :
    geo r n a b ∈ Supported P n r :=
  Subgroup.subset_closure ⟨a,b,hab,hb,h,rfl⟩

theorem supported_map {P : ℕ → ℕ → Prop} {G : Type*} [Group G]
    (f : Twisted n r →* G) (S : Subgroup G)
    (h : ∀ a b, a < b → b ≤ n → P a b → f (geo r n a b) ∈ S)
    {g : Twisted n r} (hg : g ∈ Supported P n r) : f g ∈ S := by
  have e : Supported P n r ≤ S.comap f := by
    rw [Supported,Subgroup.closure_le]
    rintro _ ⟨a,b,hab,hb,hp,rfl⟩
    exact h a b hab hb hp
  exact e hg

theorem all_map {G : Type*} [Group G] (f : Twisted n r →* G) (S : Subgroup G)
    (h : ∀ a b, a < b → b ≤ n → f (geo r n a b) ∈ S) (g : Twisted n r) :
    f g ∈ S := by
  have e : ⊤ ≤ S.comap f := by
    rw [← geo_generate,Subgroup.closure_le]
    rintro _ ⟨a,b,hab,hb,rfl⟩
    exact h a b hab hb
  exact e (Subgroup.mem_top g)

theorem next_support {i : ℕ} (h : Cuts β m n) (hi : i < m)
    (J : Join t (size β i) s (β i))
    {x : Twisted t r} (hx : x ∈ Supported (Inside β i) t r) (y : Twisted (size β i) r) :
    clutchHom r J.sum J.mark J.one (x,y) ∈ Supported (Inside β (i+1)) s r := by
  rw [clutchHom_mk]
  apply Subgroup.mul_mem
  · refine supported_map _ _ ?_ hx
    rintro a b hab hb ⟨j,hj,hja,hjb⟩
    have hbi := hjb.trans (h.le (show j+1 ≤ i from hj) hi.le)
    rw [outer_geo _ _ _ hab hb,outerCut,outerCut,ite_eq_left hbi,ite_eq_left (hab.le.trans hbi)]
    exact supported_geo hab (by have := J.sum; have := J.one; omega)
      ⟨j,by omega,hja,hjb⟩
  · apply all_map
    intro a b hab hb
    rw [inner_geo _ _ hab hb]
    have := J.sum
    have := J.mark
    refine supported_geo (by omega) (by omega) ⟨i,by omega,by omega,?_⟩
    have := h.mono i (i+1) (by omega) hi
    unfold size at hb
    omega

def DiskInterval (β : ℕ → ℕ) (m a b : ℕ) : Prop :=
  Inside β (m+1) a b ∨ (a = 0 ∧ β m ≤ b)

theorem widen {P Q : ℕ → ℕ → Prop} (h : ∀ a b, P a b → Q a b) :
    Supported P n r ≤ Supported Q n r := by
  rw [Supported,Subgroup.closure_le]
  rintro _ ⟨a,b,hab,hb,e,rfl⟩
  exact supported_geo hab hb (h a b e)

theorem last_support (hs : 2 ≤ size β m) (e : t = β m) (last : β (m+1) = n+1)
    (J : Join (size β m) t n 0)
    {x : Twisted t r} (hx : x ∈ Supported (Inside β m) t r)
    (y : Twisted (size β m) r) :
    clutchHom r J.sum J.mark J.one (y,x) ∈ Supported (DiskInterval β m) n r := by
  rw [clutchHom_mk]
  apply Subgroup.mul_mem
  · apply all_map
    intro a b hab hb
    rw [outer_geo _ _ _ hab hb,outerCut,outerCut,ite_eq_right (by omega : ¬b ≤ 0)]
    have := J.sum
    have := J.one
    split
    · exact supported_geo (by omega) (by omega) (Or.inr ⟨by omega,by omega⟩)
    · exact supported_geo (by omega) (by omega) (Or.inl ⟨m,by omega,by omega,by omega⟩)
  · refine supported_map _ _ ?_ hx
    rintro a b hab hb ⟨j,hj,hja,hjb⟩
    rw [inner_geo _ _ hab hb,Nat.zero_add,Nat.zero_add]
    exact supported_geo hab (by have := J.sum; omega) (Or.inl ⟨j,by omega,hja,hjb⟩)

end Slots

end LeanK6.Divisibility.RootForms
end
