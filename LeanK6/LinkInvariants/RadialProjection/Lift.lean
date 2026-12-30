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

public import LeanK6.LinkInvariants.RadialProjection.Height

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

structure Follows (l : Filter I) (F : I → Leg m → ℝ → E3) (P : Leg m → ℝ → E3) : Prop where
  exact : Rising P
  approx : ∀ᶠ i in l, Rising (F i)
  tends : ∀ A, Converges l (fun i => F i A) (P A)

theorem coord_limit {X : I → E3} {p : E3} (h : Tendsto X l (𝓝 p)) (k : Fin 3) :
    Tendsto (fun i => X i k) l (𝓝 (p k)) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.tendsto _).comp h

namespace Follows

theorem pull (h : Follows l F P) {U : J → I} (u : Tendsto U k l) : Follows k (F ∘ U) P :=
  ⟨h.exact,u.eventually h.approx,fun A => (h.tends A).pull u⟩

theorem fixed (h : Follows l F P) (A : Leg m) (s : ℝ) :
    Tendsto (fun i => F i A s) l (𝓝 (P A s)) :=
  (h.tends A).along tendsto_id tendsto_const_nhds

theorem zone (h : Follows l F P) (a : Zone P A y) {Y : I → ℝ} (u : Tendsto Y l (𝓝 y)) :
    ∀ᶠ i in l, Zone (F i) A (Y i) :=
  ((coord_limit (h.fixed A (-(1/4))) 1).eventually_lt u a.1).and
    (u.eventually_lt (coord_limit (h.fixed A (1/4)) 1) a.2)

theorem invert (h : Follows l F P) (a : Zone P A y) {Y : I → ℝ} (u : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => pick (F i) A (Y i)) l (𝓝 (pick P A y)) := by
  have q := (h.exact.present a).1
  have w := (h.exact.present a).2
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨v,hv,vt⟩ := exists_between (max_lt hb q.1)
    have vc : v ∈ core := ⟨(max_lt_iff.mp hv).2,vt.trans q.2⟩
    have ve : P A v 1 < y := (h.exact.mono A (Ioo_subset_Icc_self vc) (Ioo_subset_Icc_self q) vt).trans_eq w
    filter_upwards [(coord_limit (h.fixed A v) 1).eventually_lt u ve,h.zone a u,h.approx]
      with i hz he hi
    exact (max_lt_iff.mp hv).1.trans ((hi.at_unique A (Ioo_subset_Icc_self vc)).symm.trans_lt
      (hi.pick_lt (hi.inside A vc) he hz))
  · intro b hb
    obtain ⟨v,vt,hv⟩ := exists_between (lt_min hb q.2)
    have vc : v ∈ core := ⟨q.1.trans vt,(lt_min_iff.mp hv).2⟩
    have ve : y < P A v 1 := w.symm.trans_lt (h.exact.mono A (Ioo_subset_Icc_self q) (Ioo_subset_Icc_self vc) vt)
    filter_upwards [u.eventually_lt (coord_limit (h.fixed A v) 1) ve,h.zone a u,h.approx]
      with i hz he hi
    exact ((hi.pick_lt he (hi.inside A vc) hz).trans_eq (hi.at_unique A (Ioo_subset_Icc_self vc))).trans
      (lt_min_iff.mp hv).1

theorem eval (h : Follows l F P) (a : Zone P A y) {Y : I → ℝ} (u : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => atY (F i) A (Y i)) l (𝓝 (atY P A y)) :=
  (h.tends A).along tendsto_id (h.invert a u)

theorem local_eval (h : Follows l F P) (a : Zone P A y) :
    Tendsto (fun z : I × ℝ => atY (F z.1) A z.2) (l ×ˢ 𝓝 y) (𝓝 (atY P A y)) :=
  (h.pull tendsto_fst).eval a tendsto_snd

end Follows

def Tracks (l : Filter I) (F : I → Leg m → ℝ → E3) (P : Leg m → ℝ → E3) : Prop :=
  ∀ A t (L : Probe), 0 < L (deriv (P A) t) →
    ∃ a d, t ∈ Ioo a d ∧ ∀ᶠ i in l, StrictMonoOn (L ∘ F i A) (Ioo a d)


theorem Rising.constant (h : Rising P) (l : Filter I) : Follows l (fun _ => P) P :=
  ⟨h,Eventually.of_forall fun _ => h,fun A t => ((h.continuous A).tendsto t).comp tendsto_snd⟩

theorem Rising.atY_tendsto (h : Rising P) (a : Zone P A y) : ContinuousAt (atY P A) y :=
  (h.constant (𝓝 y)).eval a tendsto_id

theorem tracks_constant (h : ∀ A, ContDiff ℝ ∞ (P A)) (l : Filter I) : Tracks l (fun _ => P) P := by
  intro A t L p
  have v := L.continuous.comp ((h A).continuous_deriv (by simp))
  obtain ⟨a,d,h₁,h₂⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (v.continuousAt.preimage_mem_nhds (lt_mem_nhds p) (x := t))
  exact ⟨a,d,h₁,Eventually.of_forall fun _ =>
    positive_derivative fun x hx => ⟨(h A).differentiable (by simp) x,h₂ hx⟩⟩

end LeanK6.Divisibility.Radial
end

