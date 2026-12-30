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
public import LeanK6.SphereIntegrality.NormDeformations.Plane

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
open Polar Matrix
variable {K E : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {n : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P a C θ : ℝ} {z : E} {F : E → Polar n K} {N : E → ℂ → Vec n K → ℝ}

theorem Polar.Represents.identity_entry {D B : Polar n K} {R ε : ℝ}
    {L M : ℂ → Vec n K → ℝ}
    (f : D.Represents P R L) (g : B.Represents P R M)
    (i j : Fin n) (v : ℂ) (hv : ‖v‖ ≤ R)
    (h : Real.log (L v (B.b j)) - Real.log (M v (B.b j)) ≤ ε)
    {s r : ℝ} (hp : 0 < P) (hr : Cong P r (D.u i)) (hs : Cong P s (B.u j)) :
    ‖D.changeTo B 1 i j‖ ≤ Real.exp (B.p j - D.p i + ε +
      ⟪v,phase P s - phase P r⟫) := by
  rw [hr.phase_eq hp,hs.phase_eq hp]
  exact f.entry g i j 1 v hv (by simpa only [Units.val_one,toLin'_apply',
    mulVecLin_one,LinearMap.id_apply] using h)

theorem Variation.pair (hp : 0 < P) (ha : 0 ≤ a) (hc : 0 ≤ C) (t : 0 < θ)
    (rep : ∀ w, (F w).Represents P (reachRadius n P a) (N w))
    (b : Variation N z P (reachRadius n P a) C θ)
    (x y : E → E) (pair : ∀ w, (x w = w ∧ y w = z) ∨ (x w = z ∧ y w = w))
    {r s : E → ℝ} (dr : DifferentiableAt ℝ r z) (ds : DifferentiableAt ℝ s z) :
    ∀ᶠ w in 𝓝 z, ∀ i j, Cong P (r w) ((F (x w)).u i) → Cong P (s w) ((F (y w)).u j) →
      NearCost n P a θ ((C+1)*dist w z) ((F (x w)).u i) ((F (y w)).u j)
        ((F (y w)).p j-(F (x w)).p i) ‖(F (x w)).changeTo (F (y w)) 1 i j‖ := by
  let J := fun w h m => ∃ i j, Cong P (r w) ((F (x w)).u i) ∧ Cong P (s w) ((F (y w)).u j) ∧
      h = (F (y w)).p j-(F (x w)).p i ∧ m = ‖(F (x w)).changeTo (F (y w)) 1 i j‖
  have R₀ := (reachRadius_pos n hp ha).le
  have test (w : E) (v : ℂ) (hv : ‖v‖ ≤ reachRadius n P a) (ε : ℝ)
      (h : ∀ u, u ≠ 0 → (Straight (N w) (reachRadius n P a) (phase P (s w)) u ∨
          Straight (N z) (reachRadius n P a) (phase P (s w)) u) →
          |Real.log (N w v u) - Real.log (N z v u)| ≤ ε) :
      ∀ l m, J w l m → m ≤ Real.exp (l+ε+⟪v,phase P (s w) - phase P (r w)⟫) := by
    rintro _ _ ⟨i,j,hr,hs,rfl,rfl⟩
    apply (rep _).identity_entry (rep _) i j v hv _ hp hr hs
    have line := (rep (y w)).line R₀ j
    rw [← hs.phase_eq hp] at line
    have ne := (F (y w)).b.ne_zero j
    have e := h _ ne (by
      rcases pair w with ⟨-,e⟩|⟨-,e⟩
      · right; rwa [← e]
      · left; simpa only [e] using line)
    rcases pair w with ⟨g,k⟩|⟨g,k⟩
    · rw [g,k]
      rw [k] at e
      exact (le_abs_self _).trans e
    · rw [g,k]
      rw [k] at e
      rw [← neg_sub]
      exact (neg_le_abs _).trans e
  have h : ∀ᶠ w in 𝓝 z, ∀ l m, J w l m → NearCost n P a θ ((C+1)*dist w z) (r w) (s w) l m := by
    apply local_cost hp ha t hc dr ds
    · intro v hv ε hε
      filter_upwards [b.small v hv ε hε] with w h
      exact test w v hv ε (fun u ne _ => h u ne)
    · filter_upwards [b.base] with w h l m j
      simpa only [inner_zero_left, add_zero] using
        test w 0 (by simpa using R₀) _ (fun u ne _ => h u ne) l m j
    · intro eq
      have lim : Tendsto (fun w => phase P (s w)) (𝓝 z) (𝓝 (phase P (r z))) := by
        rw [← eq]; exact ((phase_cont P).continuousAt.comp ds.continuousAt).tendsto
      filter_upwards [b.tuned _ _ lim] with w h
      exact test w _ (focus_inside n hp ha _).le _ h
  filter_upwards [h] with w hw i j hr hs
  exact (hw _ _ ⟨i,j,hr,hs,rfl,rfl⟩).labels hr hs

theorem Variation.cost (hp : 0 < P) (ha : 0 ≤ a) (hc : 0 ≤ C) (t : 0 < θ)
    (rep : ∀ w, (F w).Represents P (reachRadius n P a) (N w))
    (b : Variation N z P (reachRadius n P a) C θ) (l : Labeled F z P) :
    ∀ᶠ w in 𝓝 z,
      Cost P a θ ((C+1)*dist w z) (F z).p (F w).p (F z).u (F w).u ((F z).changeTo (F w) 1) ∧
      Cost P a θ ((C+1)*dist w z) (F w).p (F z).p (F w).u (F z).u ((F w).changeTo (F z) 1) := by
  obtain ⟨ι,_,r,dr,labels⟩ := l
  have s (i : Fin n) : DifferentiableAt ℝ (fun _ : E => (F z).u i) z := differentiableAt_const _
  have right := eventually_all.mpr fun i => eventually_all.mpr fun k =>
    b.pair hp ha hc t rep (fun _ => z) id (fun _ => Or.inr ⟨rfl,rfl⟩) (s i) (dr k)
  have left := eventually_all.mpr fun i => eventually_all.mpr fun k =>
    b.pair hp ha hc t rep id (fun _ => z) (fun _ => Or.inl ⟨rfl,rfl⟩) (dr k) (s i)
  filter_upwards [labels,right,left] with w hw h g
  constructor
  · intro i j
    obtain ⟨k,hk⟩ := hw j
    exact h i k i j (Cong.refl P _) hk
  · intro i j
    obtain ⟨k,hk⟩ := hw i
    exact g j k i j hk (Cong.refl P _)

end Tilt
end SphereIntegrality
end
