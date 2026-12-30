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
public import LeanK6.SphereIntegrality.NormDeformations.Speed
public import LeanK6.SphereIntegrality.NormDeformations.Rates

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open scoped RealInnerProductSpace
open Module HarmonicMaps Matrix

def Straight {W : Type} (N : ℂ → W → ℝ) (R : ℝ) (q : ℂ) (u : W) : Prop :=
  ∀ v : ℂ, ‖v‖ ≤ R → Real.log (N v u) = Real.log (N 0 u) + ⟪v,q⟫

variable {K : Type} [NontriviallyNormedField K] {n : ℕ}

structure Polar (n : ℕ) (K : Type) [Field K] where
  b : Frame n K
  p : Fin n → ℝ
  u : Fin n → ℝ

namespace Polar

abbrev Vec (n : ℕ) (K : Type) := Fin n → K

def Represents (F : Polar n K) (P R : ℝ) (N : ℂ → Vec n K → ℝ) : Prop :=
  ∀ v : ℂ, ‖v‖ ≤ R → N v = wnorm F.b (fun j => F.p j + ⟪v,phase P (F.u j)⟫)

variable {P R a θ ε : ℝ} {N M : ℂ → Vec n K → ℝ} {F G : Polar n K}

theorem Represents.zero (h : F.Represents P R N) (r : 0 ≤ R) :
    N 0 = wnorm F.b F.p := by
  simpa using h 0 (by simpa using r)

variable [IsUltrametricDist K]

theorem Represents.line (h : F.Represents P R N) (r : 0 ≤ R) (j : Fin n) :
    Straight N R (phase P (F.u j)) (F.b j) := by
  intro v hv
  rw [h v hv,h.zero r,wnorm_basis,wnorm_basis,Real.log_exp,Real.log_exp]

def changeTo (F G : Polar n K) (J : IsoMat n K) : Sq n K :=
  (basisMap F.b).val * J.val * ((basisMap G.b)⁻¹).val

theorem Represents.entry (f : F.Represents P R N) (g : G.Represents P R M)
    (i j : Fin n) (J : IsoMat n K) (v : ℂ) (hv : ‖v‖ ≤ R)
    (h : Real.log (N v (toLin' J.val (G.b j))) - Real.log (M v (G.b j)) ≤ ε) :
    ‖F.changeTo G J i j‖ ≤ Real.exp (G.p j - F.p i + ε +
      ⟪v,phase P (G.u j) - phase P (F.u i)⟫) := by
  rw [changeTo,basisMap_apply]
  rw [g v hv,wnorm_basis,Real.log_exp,f v hv] at h
  rw [inner_sub_right]
  let q := fun k => F.p k + ⟪v,phase P (F.u k)⟫
  let u := toLin' J.val (G.b j)
  have h' : wnorm F.b q u ≤ Real.exp (G.p j + ⟪v,phase P (G.u j)⟫ + ε) := by
    by_cases hu : u = 0
    · rw [hu,wnorm_zero]; exact (Real.exp_pos _).le
    apply (Real.log_le_iff_le_exp (wnorm_pos _ _ hu)).mp
    change Real.log (wnorm F.b q u) - _ ≤ ε at h
    linarith
  have bound := (coord_le F.b q u i).trans h'
  rw [← le_div_iff₀ (Real.exp_pos _),← Real.exp_sub] at bound
  exact bound.trans_eq (by congr 1; unfold q; ring)

theorem Represents.isometry (f : F.Represents P (reachRadius n P a) N)
    (g : G.Represents P (reachRadius n P a) M) (hp : 0 < P) (ha : 0 ≤ a)
    (J : IsoMat n K) (h : ∀ v : ℂ, ‖v‖ ≤ reachRadius n P a →
      ∀ u, N v (toLin' J.val u) = M v u) :
    Cost P a θ 0 F.p G.p F.u G.u (F.changeTo G J) := by
  intro i j
  apply action_cost hp ha
  intro v hv
  simpa only [add_zero] using f.entry g i j J v hv
    (show Real.log (N v (toLin' J.val (G.b j))) - Real.log (M v (G.b j)) ≤ 0 by
      rw [h v hv,sub_self])

end Polar

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Zero W]

structure Variation (N : E → ℂ → W → ℝ) (z : E) (P R C θ : ℝ) : Prop where
  base : ∀ᶠ w in 𝓝 z, ∀ u, u ≠ 0 →
    |Real.log (N w 0 u) - Real.log (N z 0 u)| ≤ C * dist w z
  small : ∀ v : ℂ, ‖v‖ ≤ R → ∀ ε > 0, ∀ᶠ w in 𝓝 z, ∀ u, u ≠ 0 →
    |Real.log (N w v u) - Real.log (N z v u)| ≤ ε
  tuned : ∀ r : ℝ, ∀ s : E → ℂ, Tendsto s (𝓝 z) (𝓝 (phase P r)) →
    ∀ᶠ w in 𝓝 z, ∀ u, u ≠ 0 → (Straight (N w) R (s w) u ∨ Straight (N z) R (s w) u) →
      |Real.log (N w (focus P r) u) - Real.log (N z (focus P r) u)| ≤ θ * (C * dist w z)

def Labeled (F : E → Polar n K) (z : E) (P : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (f : ι → E → ℝ),
    (∀ i, DifferentiableAt ℝ (f i) z) ∧
    ∀ᶠ w in 𝓝 z, ∀ j, ∃ i, Cong P (f i w) ((F w).u j)

end Tilt
end SphereIntegrality
end
