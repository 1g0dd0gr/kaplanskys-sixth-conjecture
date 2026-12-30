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

public import LeanK6.Rigidity.BoundaryForms.Intervals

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

variable {m n : ℕ} (r : ℕ) [NeZero r] (hm : 2 ≤ m) {β : ℕ → ℕ} (h : Cuts β m n)

abbrev Partial (i : ℕ) (hi : i ≤ m) := Gluing (Parameters β m r)
  hm (hm.trans (increasing h i hi).size) (band r (increasing h i hi))

def extend (i : ℕ) (hi : i < m) (U : Partial r hm h i hi.le) :
    Partial r hm h (i+1) hi := by
  have h₁ := h.mono i (i+1) (by omega) hi
  have e := boundary h i hi
  by_cases hs : 2 ≤ size β i
  · have hv : β i < expand β i m := by
      rw [expand,ite_eq_right (Nat.not_le_of_lt hi)]
      omega
    let K : Join (expand β i m) (size β i) (expand β (i+1) m) (β i) := ⟨e,hv,by omega⟩
    let B := increasing h i hi.le
    refine (U.outer K hs (hm.trans (increasing h (i+1) hi).size)
      (factor β m r i hi.le hs)).change (band_unique _ _ ?_)
    intro a b hab hb
    rw [MonoidHom.comp_apply,band_geo _ hab hb,
      outer_geo _ _ _ (B.mono a b hab hb) ((B.le hb le_rfl).trans B.last),step h i hi a,step h i hi b]
  · have hw : size β i = 1 := by unfold size at *; omega
    refine resize U (by omega) (fun a _ => ?_)
    rw [step h i hi,hw,outerCut]
    simp

def prefixFamily (hz : β 0 = 0) : ∀ i (hi : i ≤ m), Partial r hm h i hi
  | 0, hi => by
      let I := Gluing.identity (Parameters β m r) r hm
      have e : m = expand β 0 m := (base hz m).symm
      let h₀ : Cuts (fun x => x) m m := ⟨fun _ _ u _ => u,le_rfl⟩
      exact resize (I.change (band_fixed h₀).symm) e (fun a _ => (base hz a).symm)
  | i+1, hi => extend r hm h i hi (prefixFamily hz i (Nat.le_of_succ_le hi))

def complete (hz : β 0 = 0) (last : β (m+1) = n+1) :
    Gluing (Parameters β m r) hm (hm.trans h.size) (band r h) := by
  let U := prefixFamily r hm h hz m le_rfl
  have e : expand β m m = β m := by rw [expand,ite_eq_left le_rfl]
  have w (a) (ha : a ≤ m) : expand β m a = β a := by rw [expand,ite_eq_left ha]
  have hs := h.last
  by_cases hs' : 2 ≤ size β m
  · have aux : size β m + expand β m m = n+1 := by unfold size; omega
    let K : Join (size β m) (expand β m m) n 0 :=
      ⟨aux,by omega,le_trans (by decide : 1 ≤ 2) (hm.trans (increasing h m le_rfl).size)⟩
    let B := increasing h m le_rfl
    refine (U.inner K hs' (hm.trans h.size) (factor β m r m le_rfl hs')).change (band_unique _ _ ?_)
    intro a b hab hb
    rw [MonoidHom.comp_apply,band_geo _ hab hb,inner_geo _ _ (B.mono a b hab hb)
      ((B.le hb le_rfl).trans B.last),Nat.zero_add,Nat.zero_add,w a (by omega),w b hb]
  · exact resize U (by unfold size at hs'; omega) w

end Slots


end LeanK6.Divisibility.RootForms
end
