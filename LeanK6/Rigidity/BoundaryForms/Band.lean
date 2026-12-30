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

public import LeanK6.Rigidity.BoundaryForms.Slice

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

namespace Slice

variable {m t s a n r : ℕ} [NeZero r] (J : Join t s n a)
    (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)

include hs in
def outside (q : Labelled s r) : Slice ht hn
    ((clutchHom r J.sum J.mark J.one).comp (MonoidHom.inl _ _)) where
  base := (rootClutch J r).horizontal (rootPoint q.proj)
  lift p := J.glue p q
  act g p := ((labelledClutch J r).comp ((labelled t r).left (labelled s r) q)).equiv g p
  hol := theory.comp (theory.alg_left (stack r ht) (stack r hs) q) (clutch_algebraic J r ht hs hn)
  square := model_clutch_horizontal J ht hs hn q

include ht in
def inside (p : Labelled t r) : Slice hs hn
    ((clutchHom r J.sum J.mark J.one).comp (MonoidHom.inr _ _)) where
  base := (rootClutch J r).vertical (rootPoint p.proj)
  lift q := J.glue p q
  act g q := ((labelledClutch J r).comp ((labelled t r).right (labelled s r) p)).equiv g q
  hol := theory.comp (theory.alg_right (stack r ht) (stack r hs) p) (clutch_algebraic J r ht hs hn)
  square := model_clutch_vertical J ht hs hn p

def outer (q : Labelled s r) : Slice ht hn (outerHom r J.sum J.mark J.one) :=
  (outside J ht hs hn q).change (clutch_inl _ _ _)

def inner (p : Labelled t r) : Slice hs hn (innerHom r J.sum J.mark) :=
  (inside J ht hs hn p).change (clutch_inr _ _ _)

variable (r : ℕ) [NeZero r] (hm : 2 ≤ m)

theorem skip_realized (u : ℕ) (hu : u ≤ m+1) :
    Nonempty (Slice hm (Nat.le.step hm) (band r (skip_cuts m u))) := by
  obtain ⟨x⟩ := (spheres r).exists_point 2 le_rfl
  rcases Nat.eq_zero_or_pos u with rfl|pos
  · let K : Join 2 m (m+1) 1 := ⟨by omega,by omega,by omega⟩
    exact ⟨(inner K le_rfl hm (by omega) x).change (band_unique _ _ fun a b hab hb => by
      rw [inner_geo _ _ hab hb,skip,skip,ite_eq_right (by omega),ite_eq_right (by omega),
        Nat.add_comm 1 a,Nat.add_comm 1 b])⟩
  by_cases hu' : u = m+1
  · let K : Join 2 m (m+1) 0 := ⟨by omega,by omega,by omega⟩
    exact ⟨(inner K le_rfl hm (by omega) x).change (band_unique _ _ fun a b hab hb => by
      rw [inner_geo _ _ hab hb,skip,skip,ite_eq_left (by omega),ite_eq_left (by omega),
        Nat.zero_add,Nat.zero_add])⟩
  · let K : Join m 2 (m+1) (u-1) := ⟨by omega,by omega,by omega⟩
    refine ⟨(outer K hm le_rfl (by omega) x).change (band_unique _ _ ?_)⟩
    intro a b hab hb
    have k (v : ℕ) : outerCut (u-1) 2 v = skip u v := by
      unfold outerCut skip
      split_ifs <;> omega
    rw [outer_geo _ _ _ hab hb,k,k]

theorem band_realized {β : ℕ → ℕ} (h : Cuts β m n) :
    Nonempty (Slice hm (hm.trans h.size) (band r h)) := by
  obtain ⟨d,rfl⟩ : ∃ d, n = m+d := ⟨n-m,by have := h.size; omega⟩
  induction d generalizing β with
  | zero => exact ⟨(identity r hm).change (band_fixed h).symm⟩
  | succ d ih =>
    obtain ⟨u,hu,β',h',back⟩ := h.exists_skip
    obtain ⟨F⟩ := ih h'
    obtain ⟨G⟩ := skip_realized r (hm.trans h'.size) u hu
    refine ⟨(F.comp G).change (band_unique _ _ ?_)⟩
    intro a b hab hb
    rw [MonoidHom.comp_apply,band_geo h' hab hb,
      band_geo _ (h'.mono a b hab hb) ((h'.le hb le_rfl).trans h'.last),back a (by omega),back b hb]

end Slice


end LeanK6.Divisibility.RootForms
end
