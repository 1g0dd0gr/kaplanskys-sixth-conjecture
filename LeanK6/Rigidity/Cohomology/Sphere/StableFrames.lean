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

public import LeanK6.Rigidity.Cohomology.Sphere.StableLimit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
§4.6. Each marking frame is read in the coordinate of the terminal component whose
special points include that marking. Its Laurent order is corrected by the derivative
of the component coordinate. The nonvanishing analytic factor contributes zero
winding. Scaling back from the component gives the family of ordered framed curves
used in the angular monodromy calculation.
-/

noncomputable section

open Filter Set Metric Topology
open scoped Topology Classical BigOperators unitInterval

namespace LeanK6.PeriodMaps.Sphere.Geo

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 5600
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5400

namespace Cluster.ExpansionData.StableLimit

open LeanK6.PeriodMaps.Atlas PathClasses
open LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts

variable {J : Type} [Fintype J] {z v : J → ℂ → ℂ}
  {T : ExpansionData z} {A : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card}
  {L : Mark.FrameLaurent v} (M : T.StableLimit A L)

def componentFrames : Mark.FrameLaurent (T.terminalFrame A (v := v)) where
  exp i := L.exp i - (T.terminalDepth A i : ℤ)
  factor := L.factor
  radius := M.radius
  radius_pos := M.positive
  data := M.frame

open Mark in
theorem component_winding (r : ℝ) (hr : 0 < r) (lt : r < M.radius) :
    ∃ q : Path (1 : J → ℂˣ) 1,
      (∀ t i, (q t i : ℂ) =
        T.terminalFrame A (v := v) i (Mark.positive (radiusUnit r hr) t : ℂ) /
        T.terminalFrame A (v := v) i (r : ℂ)) ∧
      loop q = PathClasses.pi (Y := fun _ : J => ℂˣ) 1
        (fun i => loop (Mark.positive 1) ^ (L.exp i - (T.terminalDepth A i : ℤ))) :=
  M.componentFrames.positive_winding r hr lt

/-- Recover the original frames from the Laurent form in the terminal
component and the change of tangent coordinates. -/
theorem read_frames {n : ℕ} (e : Fin n ≃ J) {R : ℝ} (hR : R ≤ M.radius) :
    ∃ frames : C(Parameter R, Frames n), ∀ t i, (frames t i).val = v (e i) t.val := by
  let d (i : J) := T.terminalDepth A i
  let a (i : J) := L.exp i - (d i : ℤ)
  let b (t : Parameter R) (i : J) := (t.val ^ a i * L.factor i t.val) * t.val ^ d i
  have ht (t : Parameter R) : t.val ∈ ball (0 : ℂ) M.radius :=
    ball_subset_ball hR t.property.1
  have nt (t : Parameter R) : t.val ≠ 0 := t.property.2
  have nz (t : Parameter R) (i : J) : b t i ≠ 0 :=
    mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (nt t))
      ((M.frame i).nonzero _ (ht t))) (pow_ne_zero _ (nt t))
  have cont (i : J) : Continuous (fun t : Parameter R => b t i) := by
    have f : Continuous (fun t : Parameter R => L.factor i t.val) :=
      (M.frame i).analytic.continuousOn.comp_continuous continuous_subtypeVal ht
    have p : Continuous (fun t : Parameter R => t.val) := continuous_subtypeVal
    exact ((p.zpow₀ _ (fun t => Or.inl (nt t))).mul f).mul (p.pow _)
  refine ⟨⟨fun t i => ⟨b t (e i), nz t (e i)⟩,
    continuous_pi (fun i => (cont (e i)).subtype_mk _)⟩, ?_⟩
  intro t i
  have l := (M.frame (e i)).eq_mul _ (ht t) (nt t)
  unfold terminalFrame at l
  exact ((div_eq_iff (pow_ne_zero _ (nt t))).mp l).symm

end Cluster.ExpansionData.StableLimit

namespace SphericalChart.Sites
open Cluster

open LeanK6.ColoredSpheres.Braid DiskBraids
open Atlas Atlas.PathClasses Geo.Latitude Geo.Petal Rotate ColoredDisk ColoredDisk.FramedLifts
open scoped unitInterval
section SameArc
variable {α : Type*} (w : List α) {B : ByLength w.length} (D : Sites B) (f : ℂ → B.Space)
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (θ : α → Kˣ) (ρ : DiskBraids.colored w →* Module.End K V)
variable (N : ℕ) (n : 0 < N) (ph : ∀ i, θ i ^ N = 1) (kill : ∀ b ∈ turns w, (ρ b)^N=1)

include n ph kill in
theorem small_stable_given
    (A : Gauged (fun i t => D.pos i (f t))) (T : ExpansionData A.mark)
    (L : Mark.FrameLaurent (A.moveFrame (heads w D f))) :
    ∃ M : T.StableLimit (gauge_anchors D f A T) L,
      ∀ᶠ (r : ℝ) in 𝓝[>] (0 : ℝ), r < M.radius ∧
        ∀ {x : B.Space} (b : Path x x),
          (∀ u, b u = f ((r : ℂ) * (positiveCircle u : ℂ))) →
          ∃ (x' : Ordered w.length) (q : Path x' x'),
            (∀ u, B.normalize (q u) = b u) ∧
            ExpansionData.Reads w D.idx A.mark (A.moveFrame (heads w D f)) r q ∧
            ∀ stem : Path (basepoint w) (projectFramed w x'),
              SNC.TorsionLift (framedAuto w θ ρ) (atLoop w stem q) := by
  obtain ⟨M⟩ := T.stableLimit (gauge_anchors D f A T) L
  obtain ⟨R, valid⟩ := T.linearHomotopy
  let r₀ := min R M.radius
  have ok : T.Valid r₀ :=
    T.valid_mono valid (lt_min valid.1 M.positive) (min_le_left _ _)
  obtain ⟨frames, read⟩ := M.read_frames D.idx (show r₀ ≤ M.radius from min_le_right _ _)
  have cc := T.circles_of_read w θ ρ N n ph kill D.idx (A.moveFrame (heads w D f))
    r₀ ok frames read
  refine ⟨M,?_⟩
  filter_upwards [cc,around_formula A.formula,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds M.positive)] with r c a hr
  refine ⟨hr,?_⟩
  intro x b hb
  obtain ⟨z,q,hq,qr⟩ := slice_read w D f A r a b hb
  exact ⟨z,q,hq,qr,c q qr⟩

end SameArc

end SphericalChart.Sites
end LeanK6.PeriodMaps.Sphere.Geo
