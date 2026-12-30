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

public import LeanK6.Rigidity.Cohomology.Sphere.Bending
public import LeanK6.Rigidity.Cohomology.Sphere.PuncturedJet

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

variable {m : ℕ}

def LocalForm {S : Type*} [TopologicalSpace S] (x : Ordered m) (v : S → Ordered m)
    (c : S → Fin m → ℂ) (F : PlaneFamily S) : Prop :=
  ∀ i s, ∀ᶠ q : S × ℂ in 𝓝 (s,0),
    F.move q.1 (center x i + q.2) =
      center (v q.1) i + (tangent (v q.1) i / tangent x i) *
        (q.2 / (1 + c q.1 i * q.2))

theorem corrected (x : Ordered m) (v : C(I × I,Ordered m)) (c : C(I × I,Fin m → ℂ))
    (hx : ∀ s, v (s,0) = x) (h₀ : ∀ s i, c (s,0) i = 0)
    (h₁ : ∀ t, v (1,t) = x) (h₂ : ∀ t i, c (1,t) i = 0) :
    ∃ F : PlaneFamily (I × I), (∀ s z, F.move (s,0) z = z) ∧
      (∀ t z, F.move (1,t) z = z) ∧ LocalForm x v c F := by
  obtain ⟨U⟩ := transport v
  let u : PlaneFamily (I × I) :=
    { move := U.move
      continuous := U.continuous
      bijective := U.bijective
      support := by
        obtain ⟨R,hR,_,h⟩ := U.support
        exact ⟨R,hR,h⟩ }
  obtain ⟨b,hb,he⟩ := Bending.prescribe x c
  refine ⟨u.comp b,?_,?_,?_⟩
  · intro s z
    change U.move (s,0) (b.move (s,0) z) = z
    rw [hb _ (h₀ s),U.start]
  · intro t z
    change U.move (1,t) (b.move (1,t) z) = z
    rw [hb _ (h₂ t),U.static 1 (fun t => (h₁ t).trans (hx 1).symm)]
  intro i s
  obtain ⟨r,hr,k⟩ := U.affine
  let d (q : (I × I) × ℂ) := q.2 / (1 + c q.1 i * q.2)
  have hc : ContinuousAt d (s,0) :=
    continuousAt_snd.div
      (continuousAt_const.add ((((continuous_apply i).comp c.continuous).comp
        continuous_fst).continuousAt.mul continuousAt_snd)) (by simp)
  have hd : Tendsto d (𝓝 (s,0)) (𝓝 0) := by simpa [d] using hc.tendsto
  filter_upwards [he i s,hd (Metric.closedBall_mem_nhds _ hr)] with q hq hz
  change d q ∈ Metric.closedBall 0 r at hz
  rw [Metric.mem_closedBall,dist_zero_right] at hz
  change U.move q.1 (b.move q.1 (center x i + q.2)) = _
  rw [hq,k q.1 i _ (by rw [hx,add_sub_cancel_left]; exact hz),hx,germ,add_sub_cancel_left]

def Stationary (x : Ordered m) (F : PlaneFamily I) : Prop :=
  ∀ i s, ∀ᶠ q : I × ℂ in 𝓝 (s,0), F.move q.1 (center x i + q.2) = center x i + q.2

theorem straighten {x : Ordered m} {v : I × I → Ordered m} {c : I × I → Fin m → ℂ}
    {f : PlaneFamily I} {G : PlaneFamily (I × I)}
    (hg : LocalForm x v c G)
    (hf : LocalForm x (fun t => v (0,t)) (fun t => c (0,t)) f)
    (g₀ : ∀ s z, G.move (s,0) z = z) (g₁ : ∀ t z, G.move (1,t) z = z)
    (f₀ : ∀ z, f.move 0 z = z) (hv : ∀ s, v (s,1) = x) (hc : ∀ s i, c (s,1) i = 0) :
    ∃ L : PlaneFamily I, (∀ z, L.move 0 z = f.move 1 z) ∧
      (∀ z, L.move 1 z = z) ∧ Stationary x L := by
  let a := G.pull (continuous_id.prodMk (continuous_const (y := (1 : I))))
  let b := G.pull ((continuous_const (y := (0 : I))).prodMk unitInterval.continuous_symm)
  let r := f.pull unitInterval.continuous_symm
  let L := a.comp (b.inverse.comp r)
  have eq (t : I) (z : ℂ) : L.move t z =
      G.move (t,1) ((G.plane (0,unitInterval.symm t)).symm (f.move (unitInterval.symm t) z)) := rfl
  refine ⟨L,?_,?_,?_⟩
  · intro z
    rw [eq,unitInterval.symm_zero,← G.plane_move,Homeomorph.apply_symm_apply]
  · intro z
    rw [eq,unitInterval.symm_one,f₀,g₁]
    exact (G.plane (0,0)).symm_apply_eq.mpr (g₀ 0 _).symm
  intro i s
  have h1 : Continuous fun q : I × ℂ => ((q.1,(1:I)),q.2) :=
    (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  have h2 : Continuous fun q : I × ℂ => (((0:I),unitInterval.symm q.1),q.2) :=
    (continuous_const.prodMk (unitInterval.continuous_symm.comp continuous_fst)).prodMk continuous_snd
  have h3 : Continuous fun q : I × ℂ => (unitInterval.symm q.1,q.2) :=
    (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd
  filter_upwards [(h1.continuousAt (x := (s,0))).tendsto.eventually (hg i (s,1)),
    (h2.continuousAt (x := (s,0))).tendsto.eventually (hg i (0,unitInterval.symm s)),
    (h3.continuousAt (x := (s,0))).tendsto.eventually (hf i (unitInterval.symm s))]
      with q top left given
  have hq : f.move (unitInterval.symm q.1) (center x i + q.2) =
      G.move (0,unitInterval.symm q.1) (center x i + q.2) := given.trans left.symm
  rw [eq,hq,← G.plane_move (0,unitInterval.symm q.1),Homeomorph.symm_apply_apply]
  simpa only [hv,hc,zero_mul,add_zero,div_one,div_self (tangent_ne _ _),one_mul] using top

end Punctured

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
