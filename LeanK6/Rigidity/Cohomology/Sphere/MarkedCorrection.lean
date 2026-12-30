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

public import LeanK6.Rigidity.Cohomology.Sphere.SmallPerturbation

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

namespace SmallPerturbation

variable {m : ℕ}

def AtMarks (x : Ordered m) (W : Fin m → I → ℂ → ℂ) (A : Finset (Fin m))
    (F : PlaneFamily I) : Prop :=
  (∀ t, t = 0 ∨ t = 1 → ∀ z, F.move t z = z) ∧
    ∀ i s, ∀ᶠ q : I × ℂ in 𝓝 (s,0),
      F.move q.1 (center x i + q.2) =
        center x i + q.2 + if i ∈ A then W i q.1 q.2 else 0

theorem atMarks_empty (x : Ordered m) (W : Fin m → I → ℂ → ℂ) :
    ∃ F : PlaneFamily I, AtMarks x W ∅ F := by
  let f : PlaneFamily I :=
    { move _ := id
      continuous := continuous_snd
      bijective _ := Function.bijective_id
      support := ⟨1,one_pos,fun _ _ _ => rfl⟩ }
  exact ⟨f,fun _ _ _ => rfl,fun i s => Eventually.of_forall fun q => by simp [f]⟩

variable {W : Fin m → I → ℂ → ℂ}

theorem atMarks_insert {x : Ordered m} {A : Finset (Fin m)} {F : PlaneFamily I}
    {j : Fin m} (hj : j ∉ A) (h : AtMarks x W A F)
    (hw : ∀ i, SmallPerturbation (W i)) :
    ∃ G : PlaneFamily I, AtMarks x W (Insert.insert j A) G := by
  obtain ⟨r,hr,hsep⟩ := Local.separation (ContinuousMap.const Unit x)
  obtain ⟨G,hfar,h₀,near⟩ := (hw j).extend (center x j) r hr
  refine ⟨G.comp F,fun t ht z => (h₀ t ht _).trans (h.1 t ht z),?_⟩
  intro i s
  by_cases e : i = j
  · subst i
    filter_upwards [h.2 j s,near s] with q hq kq
    change G.move q.1 (F.move q.1 (center x j + q.2)) = _
    rwa [hq,ite_eq_right hj,add_zero,ite_eq_left (Finset.mem_insert_self _ _)]
  have hc : Continuous (fun q : I × ℂ => ‖F.move q.1 (center x i + q.2) - center x j‖) :=
    ((F.continuous.comp (continuous_fst.prodMk
      (continuous_const.add continuous_snd))).sub continuous_const).norm
  have he : F.move s (center x i + 0) = center x i + 0 +
      if i ∈ A then W i s 0 else 0 := (h.2 i s).self_of_nhds
  have hs : r < ‖F.move s (center x i + 0) - center x j‖ := by
    rw [he,(hw i).origin,ite_self,add_zero,add_zero]
    exact lt_of_lt_of_le (show r < 3*r by linarith) (hsep () i j e)
  filter_upwards [h.2 i s,(hc.continuousAt (x := (s,0))).eventually (lt_mem_nhds hs)]
    with q hq kq
  change G.move q.1 (F.move q.1 (center x i + q.2)) = _
  rw [hfar _ _ (le_of_lt kq),hq]
  simp [e]

theorem extend_all (x : Ordered m) (hw : ∀ i, SmallPerturbation (W i)) :
    ∃ F : PlaneFamily I, (∀ t, t = 0 ∨ t = 1 → ∀ z, F.move t z = z) ∧
      ∀ i s, ∀ᶠ q : I × ℂ in 𝓝 (s,0),
        F.move q.1 (center x i + q.2) = center x i + q.2 + W i q.1 q.2 := by
  have he (A : Finset (Fin m)) : ∃ F, AtMarks x W A F := by
    induction A using Finset.induction_on with
    | empty => exact atMarks_empty _ _
    | @insert j A hj ih =>
      obtain ⟨F,h⟩ := ih
      exact atMarks_insert hj h hw
  obtain ⟨F,h₀,near⟩ := he Finset.univ
  exact ⟨F,h₀,fun i s => by simpa only [Finset.mem_univ,ite_true] using near i s⟩

end SmallPerturbation


end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
