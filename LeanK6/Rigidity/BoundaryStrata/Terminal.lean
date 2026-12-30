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

public import LeanK6.Rigidity.BoundaryStrata.Ordered
public import LeanK6.Rigidity.BoundaryStrata.OrderedFour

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
variable {n : ℕ} {β : ℕ → ℕ} {d : Parameters β m r}
    (hm : 2 ≤ m) (h : Cuts β m n)

theorem step (i : ℕ) (hi : i < m)
    (U : Partial r hm h i hi.le) (p : preserves U d) (q : rigid d) :
    preserves (extend r hm h i hi U) d := by
  unfold extend
  split
  · rename_i hs
    apply change
    exact outer _ _ _ _ _ p (q ⟨⟨i,Nat.lt_succ_of_le hi.le⟩,hs⟩)
  exact resize _ _ _ p

theorem partial_family (hz : β 0 = 0) (i : ℕ) (hi : i ≤ m) (q : rigid d) :
    preserves (prefixFamily r hm h hz i hi) d := by
  induction i with
  | zero =>
    rw [prefixFamily]
    apply resize
    apply change
    exact fun _ _ p => p
  | succ i ih =>
    rw [prefixFamily]
    exact step hm h i hi _ (ih (by omega)) q

theorem complete (hz : β 0 = 0) (last : β (m+1) = n+1) (q : rigid d) :
    preserves (Slots.complete r hm h hz last) d := by
  have p := partial_family hm h hz m le_rfl q
  unfold Slots.complete
  split
  · rename_i hs
    apply change
    exact inner _ _ _ _ _ p (q ⟨⟨m,by omega⟩,hs⟩)
  exact resize _ _ _ p

local notation "ht" => Nat.le_succ 2

variable {hn : 2 ≤ n} {f : Twisted 3 r →* Twisted n r}
  (U : Gluing (Parameters β 3 r) ht hn f)

structure Terminal (d : Parameters β 3 r) : Prop where
  complements : rigid d
  varying : ∀ x : Labelled 3 r, x.proj ∈ Set.range Roots.toStable →
    orderedFour β ((U.slice d).lift x)
  nodal : ∀ x : Labelled 3 r, x.proj ∉ Set.range Roots.toStable →
    Trivalent ((U.slice d).lift x)

theorem terminal (h : Cuts β 3 n) (hz : β 0 = 0) (last : β 4 = n+1)
    {d : Parameters β 3 r} (q : rigid d) :
    Terminal (Slots.complete r ht h hz last) d := by
  have p := complete ht h hz last q
  exact ⟨q,fun x u => ordered_of_grouped h hz last (p x _ (central_smooth x u))
    (grouped_complete x d ht h hz last u),
    fun x u => (rigid_iff _).mp (p x _ (central_nodal x u))⟩

theorem Terminal.realized {U : Gluing (Parameters β 3 r) ht hn f} {d : Parameters β 3 r}
    (t : Terminal U d) :
    ∃ x : Labelled 3 r, x.proj ∈ Set.range Roots.toStable ∧ orderedFour β ((U.slice d).lift x) := by
  let x := Labelled.param r (Univ.base 3)
  have hx : x.proj ∈ Set.range Roots.toStable := ⟨_,(Labelled.param_proj (Univ.base 3)).symm⟩
  exact ⟨x,hx,t.varying x hx⟩

end LeanK6.Divisibility.RootForms.Strata
end
