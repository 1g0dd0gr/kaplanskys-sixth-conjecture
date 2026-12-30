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
public import LeanK6.SphereIntegrality.NormDeformations.Circle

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

variable {P a θ x y u v h m c : ℝ} {n : ℕ}

theorem NearCost.labels (f : NearCost n P a θ c x y h m)
    (r : Cong P x u) (s : Cong P y v) : NearCost n P a θ c u v h m := by
  refine ⟨f.1,fun z => ?_⟩
  obtain ⟨d,t,hd,e⟩ := f.2 z
  exact ⟨d,t.trans (s.sub r),hd,e⟩

theorem action_cost (hp : 0 < P) (ha : 0 ≤ a)
    (est : ∀ b : ℂ, ‖b‖ ≤ reachRadius n P a →
      m ≤ Real.exp (h+⟪b,phase P y - phase P x⟫)) : NearCost n P a θ 0 x y h m := by
  have base : m ≤ Real.exp (h+0) := by
    simpa only [inner_zero_left] using est 0 (by rw [norm_zero]; exact (reachRadius_pos n hp ha).le)
  refine ⟨base,fun big => ?_⟩
  by_cases eq : phase P y = phase P x
  · exact ⟨0,by simpa using (cong_of_phase_eq hp eq).sub (Cong.refl P x) |>.symm,
      by rw [abs_zero]; exact margin_pos n hp,by simpa using base⟩
  obtain ⟨b,hb,k⟩ := phase_guard n hp ha eq
  rcases k with k|⟨d,cd,sd,ed⟩
  · have := Real.exp_lt_exp.mp (big.trans_le (est b hb))
    linarith
  · exact ⟨d,cd,sd,(est b hb).trans (Real.exp_le_exp.mpr (by rw [mul_zero]; linarith))⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}
    {r s : E → ℝ} {C : ℝ}

theorem focus_first_order (hp : 0 < P) (t : 0 < θ)
    (dr : DifferentiableAt ℝ r z) (ds : DifferentiableAt ℝ s z)
    (eq : phase P (s z) = phase P (r z)) :
    ∀ᶠ w in 𝓝 z, ⟪focus P (r z),phase P (s w) - phase P (r w)⟫ +
      (s w - r w - (s z - r z)) ≤ θ * dist w z := by
  let b := focus P (r z)
  have vanish (g : E → ℝ) (dg : DifferentiableAt ℝ g z) (e : phase P (g z) = phase P (r z)) :
      HasFDerivAt (fun w => ⟪b,phase P (g w)⟫ + g w) (0 : E →L[ℝ] ℝ) z := by
    have h := ((phase_view_deriv P (g z) b).comp_hasFDerivAt z dg.hasFDerivAt).add dg.hasFDerivAt
    have eb : b = focus P (g z) := by unfold b focus; rw [e]
    rw [eb, focus_eval hp,neg_one_smul,neg_add_cancel] at h
    rw [eb]; exact h
  have h := ((vanish s ds eq).sub (vanish r dr rfl)).isLittleO.def t
  filter_upwards [h] with w hw
  simp only [Pi.sub_apply,sub_self,show (0 : E →L[ℝ] ℝ) (w-z) = 0 from rfl,sub_zero,eq,
    Real.norm_eq_abs] at hw
  rw [dist_eq_norm,inner_sub_right]
  change ⟪b,_⟫ - ⟪b,_⟫ + _ ≤ _
  linarith [le_abs_self ((⟪b,phase P (s w)⟫ + s w - (⟪b,phase P (r w)⟫ + r w)) -
    (⟪b,phase P (r z)⟫ + s z - (⟪b,phase P (r z)⟫ + r z)))]

theorem local_cost (hp : 0 < P) (ha : 0 ≤ a) (t : 0 < θ) (hc : 0 ≤ C)
    (dr : DifferentiableAt ℝ r z) (ds : DifferentiableAt ℝ s z)
    (J : E → ℝ → ℝ → Prop)
    (decay : ∀ b : ℂ, ‖b‖ ≤ reachRadius n P a → ∀ ε > 0, ∀ᶠ w in 𝓝 z,
      ∀ h m, J w h m → m ≤ Real.exp (h+ε+⟪b,phase P (s w) - phase P (r w)⟫))
    (base : ∀ᶠ w in 𝓝 z, ∀ h m, J w h m → m ≤ Real.exp (h+C*dist w z))
    (near : phase P (s z) = phase P (r z) → ∀ᶠ w in 𝓝 z, ∀ h m, J w h m →
      m ≤ Real.exp (h+θ*(C*dist w z)+⟪focus P (r z),phase P (s w) - phase P (r w)⟫)) :
    ∀ᶠ w in 𝓝 z, ∀ h m, J w h m →
      NearCost n P a θ ((C+1)*dist w z) (r w) (s w) h m := by
  have ini : ∀ᶠ w in 𝓝 z, ∀ h m, J w h m → m ≤ Real.exp (h+(C+1)*dist w z) := by
    filter_upwards [base] with w hw h m j
    exact (hw h m j).trans (Real.exp_le_exp.mpr (by linarith [dist_nonneg (x:=w) (y:=z)]))
  let D := fun w => s w - r w - (s z - r z)
  have co (w : E) (d : ℝ) (e : Cong P d (s z - r z)) : Cong P (D w + d) (s w-r w) := by
    convert (Cong.refl P (D w)).add e using 1
    unfold D; ring
  have cD : ContinuousAt D z := (ds.continuousAt.sub dr.continuousAt).sub continuousAt_const
  have cz : D z = 0 := sub_self _
  have short (d : ℝ) (hd : |d| < margin n P) :
      ∀ᶠ w in 𝓝 z, |D w + d| < margin n P :=
    (cD.add continuousAt_const).abs.eventually (gt_mem_nhds (by simpa only [Pi.add_apply,cz,zero_add] using hd))
  by_cases eq : phase P (s z) = phase P (r z)
  · have cg : Cong P 0 (s z - r z) := by
      simpa using ((cong_of_phase_eq hp eq).sub (Cong.refl P (r z))).symm
    filter_upwards [ini,short 0 (by simpa using margin_pos n hp),near eq,
      focus_first_order hp t dr ds eq] with w h₀ h₁ h₂ h₃ h m j
    change _ + D w ≤ _ at h₃
    exact ⟨h₀ h m j,fun _ => ⟨_,co w 0 cg,h₁,
      (h₂ h m j).trans (Real.exp_le_exp.mpr (by linarith))⟩⟩
  obtain ⟨b,hb,k⟩ := phase_guard n hp ha eq
  let L := fun w => ⟪b,phase P (s w) - phase P (r w)⟫
  have cL : ContinuousAt L z := continuousAt_const.inner
    (((phase_cont P).continuousAt.comp ds.continuousAt).sub
      ((phase_cont P).continuousAt.comp dr.continuousAt))
  rcases k with k|⟨d,cd,sd,ed⟩
  · obtain ⟨ε,e₀,e⟩ := exists_between (show 0 < -a-P-1-L z from sub_pos.mpr k)
    have ev : ∀ᶠ w in 𝓝 z, L w < -a-P-1-ε := cL.eventually (gt_mem_nhds (by linarith))
    filter_upwards [ini,ev,decay b hb ε e₀] with w h₀ h₁ h₂ h m j
    refine ⟨h₀ h m j,fun big => ?_⟩
    have e' := Real.exp_lt_exp.mp (big.trans_le (h₂ _ _ j))
    change _ < h+ε+L w at e'
    linarith
  · obtain ⟨ε,e₀,e⟩ := exists_between (show 0 < -(L z + d) from neg_pos.mpr ed)
    have ev : ∀ᶠ w in 𝓝 z, L w + (D w + d) < -ε :=
      (cL.add (cD.add continuousAt_const)).eventually (gt_mem_nhds (by simp only [Pi.add_apply,cz]; linarith))
    filter_upwards [ini,ev,decay b hb ε e₀,short d sd] with w h₀ h₁ h₂ h₃ h m j
    refine ⟨h₀ h m j,fun _ => ⟨_,co w d cd,h₃,(h₂ h m j).trans (Real.exp_le_exp.mpr ?_)⟩⟩
    change h + ε + L w ≤ _
    linarith [show 0 ≤ θ*((C+1)*dist w z) by positivity]

end Tilt
end SphereIntegrality
end
