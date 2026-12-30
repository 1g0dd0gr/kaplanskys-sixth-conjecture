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

public import LeanK6.Rigidity.Cohomology.Sphere.PuncturedRoute
public import LeanK6.Rigidity.Cohomology.Sphere.OuterTranslation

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

namespace Punctured

variable {m : ℕ} {x y : Ordered (m+1)} {F : PlaneFamily I}

theorem translate (G : PlaneFamily I) (P : Fin m → ℂ) (k : Path (0 : ℂ) 0) :
    ∃ H : PlaneFamily I, (∀ t, t = 0 ∨ t = 1 → ∀ z, H.move t z = G.move t z) ∧
      ∀ i s, ∀ᶠ q : I × ℂ in 𝓝 (s,0),
        H.move q.1 (P i + q.2) = G.move q.1 (P i + q.2) - k q.1 := by
  let c : C(I × Fin m,ℂ) := ⟨fun q => G.move q.1 (P q.2),
    continuous_prod_of_discrete_right.mpr fun i =>
      G.continuous.comp (continuous_id.prodMk (continuous_const (y := P i)))⟩
  let b : C(I,ℂ) := ⟨k,k.continuous⟩
  let R := ‖c‖ + ‖b‖ + 1
  have hr : 0 < R := by unfold R; positivity
  have hb (t : I) : ‖k t‖ < R :=
    (b.norm_coe_le_norm t).trans_lt (by unfold R; linarith [norm_nonneg c])
  have hc (t : I) (i : Fin m) : ‖G.move t (P i)‖ < R :=
    (c.norm_coe_le_norm (t,i)).trans_lt (by unfold R; linarith [norm_nonneg b])
  let C := Bending.collar k.continuous hr hb
  refine ⟨C.comp G,?_,?_⟩
  · intro t ht z
    have he : k t = 0 := by rcases ht with rfl|rfl <;> simp
    change G.move t z + (-k t / R) * (Local.weight R (G.move t z) : ℂ) = _
    simp [he]
  intro i s
  have hh : Continuous (fun q : I × ℂ => ‖G.move q.1 (P i + q.2)‖) :=
    (G.continuous.comp (continuous_fst.prodMk
      (continuous_const.add continuous_snd))).norm
  have hs : ‖G.move s (P i + 0)‖ < R := by rw [add_zero]; exact hc _ _
  filter_upwards [(hh.continuousAt (x := (s,0))).eventually (gt_mem_nhds hs)] with q hq
  change G.move q.1 (P i + q.2) + (-k q.1 / R) *
    (Local.weight R (G.move q.1 (P i + q.2)) : ℂ) = _
  rw [Local.weight_inner hr (le_of_lt hq),div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne'),
    sub_eq_add_neg]

def FractionalTrack (x : Ordered (m+1)) (v : I → Ordered (m+1)) (H : PlaneFamily I) : Prop :=
  ∀ i s, ∀ᶠ q : I × ℂ in 𝓝 (s,0),
    H.move q.1 (point x i + q.2) = point (v q.1) i +
      Centered.fractional (needle (v q.1) i / needle x i) (bend x (v q.1) i) q.2

theorem PlaneMotion.adjust (h : PlaneMotion x y F) :
    ∃ (a : Path x y) (H : PlaneFamily I), H.move 0 = id ∧ H.move 1 = F.move 1 ∧
      FractionalTrack x a H := by
  obtain ⟨a,k,hp,hw⟩ := h.route
  let β (i : Fin m) (t : I) := bend x (a t) i
  have hc (i : Fin m) : Continuous (β i) := (bend_cont x i).comp a.continuous
  have hb (i : Fin m) : β i 0 = 0 := by simp [β,bend_self]
  have he (i : Fin m) : ∃ c : ℂ, ∀ᶠ d in 𝓝 (0 : ℂ),
      difference F (point x i) 1 d = Centered.fractional c (β i 1) d :=
    ⟨_,by simpa [β] using h.terminal i⟩
  obtain ⟨G,hG,hG'⟩ := Centered.prescribe (puncture m x) (F := F) h.smooth β hc hb he
  obtain ⟨H,hH,hH'⟩ := translate G (point x) k
  refine ⟨a,H,(funext (hH 0 (Or.inl rfl))).trans
    ((funext (hG 0 (Or.inl rfl))).trans h.start),
    (funext (hH 1 (Or.inr rfl))).trans (funext (hG 1 (Or.inr rfl))),?_⟩
  intro i s
  filter_upwards [hH' i s,hG' i s] with q hq hg
  simp only [center_puncture] at hg
  rw [hq,hg,hp,hw,add_sub_right_comm]

end Punctured


end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
