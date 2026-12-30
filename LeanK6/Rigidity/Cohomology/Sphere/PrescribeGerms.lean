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

public import LeanK6.Rigidity.Cohomology.Sphere.ClosureDerivative
public import LeanK6.Rigidity.Cohomology.Sphere.CenterCorrection
public import LeanK6.Rigidity.Cohomology.Sphere.MarkedCorrection

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval

namespace FramedMotion


open Topology Filter

namespace Centered

variable {m : ℕ} {F S : PlaneFamily I} {p : ℂ} {β : I → ℂ}

theorem after_correction (hu : Centered (difference F p)) (hc : Continuous β)
    (hs : ∀ s, ∀ᶠ q : I × ℂ in 𝓝 (s,0),
      S.move q.1 (p + q.2) = p + q.2 + error (difference F p) β q.1 q.2) (t : I) :
    ∀ᶠ q : I × ℂ in 𝓝 (t,0),
      (F.comp S.inverse).move q.1 (p + q.2) = F.move q.1 p +
        fractional (coeff (difference F p) q.1) (β q.1) q.2 := by
  let U := difference F p
  have ht : S.plane t (p+0) = p+0 := by
    change S.move t (p+0) = p+0
    exact (hs t).self_of_nhds.trans (by simp [hu.error_origin])
  let b (q : I × ℂ) := (q.1,(S.plane q.1).symm (p + q.2) - p)
  have hcont : Continuous b :=
    continuous_fst.prodMk ((S.continuous_plane_symm.comp
      (continuous_fst.prodMk (continuous_const.add continuous_snd))).sub continuous_const)
  have he : b (t,0) = (t,0) := by
    rw [show b (t,0) = (_,_) from rfl,(S.plane t).symm_apply_eq.mpr ht.symm,
      add_zero,sub_self]
  have hb : Tendsto b (𝓝 (t,0)) (𝓝 (t,0)) := by
    simpa only [he] using (hcont.continuousAt (x := (t,0))).tendsto
  filter_upwards [hb.eventually (hs t),hb.eventually (hu.denom_near hc t)] with q hq hk
  let d := (S.plane q.1).symm (p + q.2) - p
  have hpd : p + d = (S.plane q.1).symm (p + q.2) := add_sub_cancel _ _
  change S.plane q.1 (p+d) = p + d + error U β q.1 d at hq
  have hd : q.2 = recover (coeff U q.1) (β q.1) (U q.1 d) := by
    rw [hpd,(S.plane q.1).apply_symm_apply] at hq
    rw [← hpd,error,add_assoc,add_sub_cancel] at hq
    exact add_left_cancel hq
  change F.move q.1 ((S.plane q.1).symm (p + q.2)) = _
  rw [← hpd,hd,fractional_recover (hu.coeff_ne _) hk]
  exact (add_sub_cancel _ _).symm

theorem prescribe (x : Ordered m) (hu : ∀ i, Centered (difference F (center x i)))
    (β : Fin m → I → ℂ) (hc : ∀ i, Continuous (β i)) (hb : ∀ i, β i 0 = 0)
    (he : ∀ i, ∃ a : ℂ, ∀ᶠ d in 𝓝 (0 : ℂ),
      difference F (center x i) 1 d = fractional a (β i 1) d) :
    ∃ G : PlaneFamily I, (∀ t, t = 0 ∨ t = 1 → ∀ z, G.move t z = F.move t z) ∧
      ∀ i s, ∀ᶠ q : I × ℂ in 𝓝 (s,0),
        G.move q.1 (center x i + q.2) = F.move q.1 (center x i) +
          fractional (coeff (difference F (center x i)) q.1) (β i q.1) q.2 := by
  have hw (i : Fin m) : SmallPerturbation (error (difference F (center x i)) (β i)) := by
    obtain ⟨a,ha⟩ := he i
    exact (hu i).error_small (hc i) (hb i) ha
  obtain ⟨S,h₀,hs⟩ := SmallPerturbation.extend_all x hw
  refine ⟨F.comp S.inverse,?_,fun i => after_correction (hu i) (hc i) (hs i)⟩
  intro t ht z
  exact congrArg (F.move t) ((S.plane t).symm_apply_eq.mpr (h₀ _ ht _).symm)

end Centered


end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
