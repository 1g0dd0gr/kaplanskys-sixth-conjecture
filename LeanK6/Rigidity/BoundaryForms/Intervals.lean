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

public import LeanK6.Rigidity.BoundaryForms.Gluing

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

variable {m n n' r : ℕ} {β β' : ℕ → ℕ}

def size (β : ℕ → ℕ) (a : ℕ) : ℕ := β (a+1) - β a

def expand (β : ℕ → ℕ) (i a : ℕ) : ℕ :=
  if a ≤ i then β a else β i + (a-i)

theorem increasing (h : Cuts β m n) (i : ℕ) (hi : i ≤ m) :
    Cuts (expand β i) m (expand β i m) := by
  refine ⟨fun a b hab hb => ?_,le_rfl⟩
  unfold expand
  split_ifs with ha hb'
  · exact h.mono a b hab hb
  · have := h.le ha hi
    omega
  · omega
  · omega

theorem step (h : Cuts β m n) (i : ℕ) (hi : i < m) (a : ℕ) :
    expand β (i+1) a = outerCut (β i) (size β i) (expand β i a) := by
  have h₁ := h.mono i (i+1) (by omega) hi
  by_cases he : a ≤ i
  · have := h.le he hi.le
    simp only [expand,outerCut,ite_eq_left he,ite_eq_left (he.trans (Nat.le_succ _)),ite_eq_left this]
  · have : ¬ β i + (a-i) ≤ β i := by omega
    rw [expand,expand,ite_eq_right he,outerCut,ite_eq_right this]
    unfold size
    split
    · have e : a = i+1 := by omega
      subst a
      omega
    · omega

theorem base (hz : β 0 = 0) (a : ℕ) : expand β 0 a = a := by
  simp only [expand,hz,Nat.sub_zero,Nat.zero_add]
  split
  · have : a = 0 := by omega
    rw [this,hz]
  · rfl

theorem boundary (h : Cuts β m n) (i : ℕ) (hi : i < m) :
    expand β i m + size β i = expand β (i+1) m + 1 := by
  have h₁ := h.mono i (i+1) (by omega) hi
  rw [step h i hi,outerCut,expand,ite_eq_right (Nat.not_le_of_lt hi)]
  unfold size
  split <;> omega

abbrev Slot (β : ℕ → ℕ) (m : ℕ) := {i : Fin (m+1) // 2 ≤ size β i.val}

abbrev Parameters (β : ℕ → ℕ) (m r : ℕ) [NeZero r] :=
  (i : Slot β m) → (rootAtlas (size β i.val.val) r).Orb

variable [NeZero r]

def factor (β : ℕ → ℕ) (m r : ℕ) [NeZero r] (i : ℕ) (hi : i ≤ m) (hs : 2 ≤ size β i) :
    Parameters β m r ⥤ (rootAtlas (size β i) r).Orb where
  obj d := d ⟨⟨i,Nat.lt_succ_of_le hi⟩,hs⟩
  map b := b ⟨⟨i,Nat.lt_succ_of_le hi⟩,hs⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def resize {D : Type} [Groupoid.{0} D] {hm : 2 ≤ m} {hn : 2 ≤ n} {hn' : 2 ≤ n'}
    {h : Cuts β m n} {h' : Cuts β' m n'}
    (U : Gluing D hm hn (band r h)) (e : n = n') (w : ∀ a, a ≤ m → β a = β' a) :
    Gluing D hm hn' (band r h') := by
  subst n'
  exact U.change (band_unique _ _ (fun a b hab hb => by
    rw [band_geo h hab hb,w a (by omega),w b hb]))

end Slots


end LeanK6.Divisibility.RootForms
end
