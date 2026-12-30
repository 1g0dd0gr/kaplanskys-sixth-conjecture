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

public import LeanK6.LinkInvariants.AngularCoordinates.Secants

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Angular
open SpatialBraid LinkLimit LinkApprox Framing LeanK6.Statements.Links
open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo
open Set Filter Topology Function Annulus Annulus.Leg Radial SweepRead Spatial
open scoped Classical ContDiff
variable {m n : ℕ} {g : Equiv.Perm (Fin m)} {b : Travel g} {i j : Fin m}
    {s t u r a d ε y z : ℝ} {I J C : Type*} {l : Filter I} {k : Filter J}
    {D : Type} {es : List (SpatialBraid.Event m)} {A B : Leg m}
    {f h : Component g → ℝ → E3} {c : Component g}

def nearbyPair (l : Filter I) (t : ℝ) : Filter (I × ℝ × ℝ) :=
  (l ×ˢ 𝓝 (t,t)) ⊓ 𝓟 {z : I × ℝ × ℝ | z.2.1 < z.2.2}

theorem grow_from_slope {V : I → ℝ → E3} {D : E3} (L : Probe)
    (h : 0 < L D) (g : Tendsto (fun z : I × ℝ × ℝ => slope (V z.1) z.2.1 z.2.2)
      (nearbyPair l t) (𝓝 D)) :
    ∃ a d, t ∈ Ioo a d ∧ ∀ᶠ i in l, StrictMonoOn (L ∘ V i) (Ioo a d) := by
  have r := ((L.continuous.tendsto D).comp g).eventually (lt_mem_nhds h)
  unfold nearbyPair at r
  rw [eventually_inf_principal] at r
  obtain ⟨X,hX,Y,hY,f⟩ := eventually_prod_iff.mp r
  rw [nhds_prod_eq,eventually_prod_iff] at hY
  obtain ⟨U,hU,W,hW,j⟩ := hY
  obtain ⟨a,b,e,p⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (show {x | U x ∧ W x} ∈ 𝓝 t from hU.and hW)
  refine ⟨a,b,e,?_⟩
  filter_upwards [hX] with i hi x u y w xy
  have hx : 0 < L (slope (V i) x y) := f hi (j (p u).1 (p w).2) xy
  have z := mul_pos (sub_pos.mpr xy) hx
  rw [← smul_eq_mul,← map_smul,sub_smul_slope,vsub_eq_sub,map_sub] at z
  exact sub_pos.mp z

variable {N : I → ℕ} [∀ i, NeZero (N i)]
    {v : ∀ i, Component g → Fin (N i) → E3}

theorem paths_tracks (p : ∀ c, Periodic (f c) 1) (d : ∀ c, ContDiff ℝ 1 (f c))
    (n : Tendsto N l atTop) (a : ∀ᶠ i in l, ∀ c, NearbyFin (f c) (v i c)) :
    Tracks l (fun i => shape (v i)) (paths f) := by
  intro A t L h
  refine grow_from_slope (V := fun i => shape (v i) A) L h ?_
  have f₁ : Tendsto Prod.fst (nearbyPair l t) l := tendsto_fst.mono_left inf_le_left
  have f₂ : Tendsto Prod.snd (nearbyPair l t) (𝓝 (t,t)) := tendsto_snd.mono_left inf_le_left
  have s : Tendsto (fun z : I × ℝ × ℝ => z.2.1) (nearbyPair l t) (𝓝 t) :=
    (continuous_fst.tendsto _).comp f₂
  have u : Tendsto (fun z : I × ℝ × ℝ => z.2.2) (nearbyPair l t) (𝓝 t) :=
    (continuous_snd.tendsto _).comp f₂
  have i : ∀ᶠ z in nearbyPair l t, z.2.1 < z.2.2 :=
    mem_inf_of_right (mem_principal_self {z : I × ℝ × ℝ | z.2.1 < z.2.2})
  have g := tends_slope (N := fun z : I × ℝ × ℝ => N z.1) (v := fun z => v z.1) p d
    (n.comp f₁) (f₁.eventually a) s u i A
  exact g

theorem paths_tend (p : ∀ c, Periodic (f c) 1) (d : ∀ c, Continuous (f c))
    (n : Tendsto N l atTop) (a : ∀ᶠ i in l, ∀ c, NearbyFin (f c) (v i c))
    (A : Leg m) :
    Converges l (fun i => shape (v i) A) (paths f A) := by
  intro t
  have hn : Tendsto (fun z : I × ℝ => N z.1) (l ×ˢ 𝓝 t) atTop := n.comp tendsto_fst
  have k : ∀ᶠ z in l ×ˢ 𝓝 t, Nearby (f (part g A)) (N z.1) (repeatVertices (v z.1 (part g A))) :=
    tendsto_fst.eventually (a.mono fun i hi => (hi _).nearby (p _))
  have ht : Tendsto (fun z : I × ℝ => clock g A z.2) (l ×ˢ 𝓝 t) (𝓝 (clock g A t)) :=
    ((clock_cont g A).tendsto t).comp tendsto_snd
  have w := tendsto_polygon ((d (part g A)).continuousAt) hn k ht
  exact w

end LeanK6.Divisibility.Angular
end

