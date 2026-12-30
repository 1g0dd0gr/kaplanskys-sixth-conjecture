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

public import LeanK6.LinkInvariants.RadialProjection.Sides

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Radial
open SpatialBraid LinkLimit LinkApprox Framing LeanK6.Statements.Links
open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo
open Set Filter Topology Function Annulus Annulus.Leg
open scoped Classical ContDiff Real
variable {m n : ℕ} {g : Equiv.Perm (Fin m)} {b : Travel g} {i j : Fin m}
    {s t u r a d ε y z : ℝ} {I J C : Type*} {l : Filter I} {k : Filter J}
    {D : Type} {es : List (SpatialBraid.Event m)} {e f : SpatialBraid.Event m} {A B : Leg m}
    {P Q : Leg m → ℝ → E3} {F : I → Leg m → ℝ → E3}

structure Profile (P : Leg m → ℝ → E3) (b : Travel g) (es : List (Event m))
    (Y : Event m → ℝ) : Prop where
  transcript : Transcript b es
  joined : Joined g P
  rising : Rising P
  nested : Nested P
  bot : ∀ i, CountAt P (outside i) (low P i 1) (low P i 0)
  top : ∀ i, CountAt P (outside i) (high P i 1) (high P i 0)
  birth : ∀ i, ∀ᶠ s in 𝓝[>] (-(1/4) : ℝ),
    P (fall i) s 0 < low P i 0 ∧ low P i 0 < P (rise i) s 0
  ordered : es.Pairwise (fun e f => Y e < Y f)
  marked : ∀ e ∈ es, Marked P b e (Y e)
  accounts : ∀ A B, A ≠ B → ∀ t, Meet P A B t → Account es Y A B t

theorem profile (h : Thin b ε es) (w : Follows l F (arc b ε)) (r : Tracks l F (arc b ε))
    (j : ∀ᶠ i in l, Joined g (F i)) :
    ∀ᶠ i in l, ∃ Y, Profile (F i) b es Y := by
  obtain ⟨Y,z⟩ := locate h w r
  filter_upwards [j,w.approx,nested h w,low_count h w j,high_count h w j,birth_order h r j,
    mark_order h z,z.marked,no_extras h w r j z] with i ji v n a d q m o c
  exact ⟨Y i,h.transcript,ji,v,n,a,d,q,m,o,c⟩

theorem Marked.count (v : Marked P b e y) :
    CountAt P (before b e) y (atY P (rise e.left) y 0) :=
  fun A => (v.index A).trans (and_iff_right (v.full A)).symm

end LeanK6.Divisibility.Radial
end

