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

public import LeanK6.Rigidity.BoundaryStrata.Blocks
public import LeanK6.Rigidity.BoundaryStrata.Preserve

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Strata
open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli Orbifold
open scoped Classical

variable {m r : ℕ} [NeZero r]
open Slots

variable {n n' s t a : ℕ} {D : Type} [Groupoid.{0} D]
  {hm : 2 ≤ m} {hn : 2 ≤ n} {hn' : 2 ≤ n'} {β γ : ℕ → ℕ}
  {f : Twisted m r →* Twisted n r}

theorem grouped_change (U : Gluing D hm hn f) {g : Twisted m r →* Twisted n r}
    (e : f = g) {d : D} {x : Labelled m r} (p : grouped β m ((U.slice d).lift x)) :
    grouped β m (((U.change e).slice d).lift x) := by
  subst g
  exact p

theorem grouped_resize {h : Cuts β m n} {h' : Cuts γ m n'}
    (U : Gluing D hm hn (band r h)) (e : n = n') (w : ∀ a, a ≤ m → β a = γ a)
    {d : D} {x : Labelled m r} (p : grouped β m ((U.slice d).lift x)) :
    grouped γ m (((Slots.resize (h':=h') (hn':=hn') U e w).slice d).lift x) := by
  subst n'
  unfold Slots.resize
  exact grouped_change _ _ (relabel p (fun a ha => (w a ha).symm))

variable (x : Labelled m r) (d : Parameters β m r) (hm : 2 ≤ m) (h : Cuts β m n)

theorem grouped_step (i : ℕ) (hi : i < m) (U : Partial r hm h i hi.le)
    (p : grouped (expand β i) m ((U.slice d).lift x)) :
    grouped (expand β (i+1)) m (((extend r hm h i hi U).slice d).lift x) := by
  unfold extend
  split
  · apply grouped_change
    unfold Gluing.outer
    apply grouped_change
    apply grouped_outer _ _ p
    exact fun a _ => Slots.step h i hi a
  exact grouped_resize _ _ _ p

theorem grouped_partial (hz : β 0 = 0) (i : ℕ) (hi : i ≤ m)
    (p : x.proj ∈ Set.range Roots.toStable) :
    grouped (expand β i) m (((prefixFamily r hm h hz i hi).slice d).lift x) := by
  induction i with
  | zero =>
    rw [prefixFamily]
    apply grouped_resize
    apply grouped_change
    exact smooth_grouped hm x p
  | succ i ih =>
    rw [prefixFamily]
    exact grouped_step x d hm h i hi _ (ih (by omega))

theorem grouped_complete (hz : β 0 = 0) (last : β (m+1) = n+1)
    (p : x.proj ∈ Set.range Roots.toStable) :
    grouped β m (((Slots.complete r hm h hz last).slice d).lift x) := by
  have q := grouped_partial x d hm h hz m le_rfl p
  unfold Slots.complete
  split
  · apply grouped_change
    unfold Gluing.inner
    apply grouped_change
    apply grouped_inner _ _ (relabel q (fun a ha => (ite_eq_left ha).symm))
    intro j hj
    rw [expand,ite_eq_left le_rfl]
    exact h.le hj le_rfl
  exact grouped_resize _ _ _ q

end LeanK6.Divisibility.RootForms.Strata
end
