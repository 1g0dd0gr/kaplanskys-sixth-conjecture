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

namespace Punctured.Bending

variable {m : ℕ} {S : Type*} [TopologicalSpace S]

def Chosen (x : Ordered m) (k : S → Fin m → ℂ) (A : Finset (Fin m)) (F : PlaneFamily S) : Prop :=
  (∀ s, (∀ i ∈ A, k s i = 0) → ∀ z, F.move s z = z) ∧
    ∀ i s, ∀ᶠ q : S × ℂ in 𝓝 (s,0),
      F.move q.1 (center x i + q.2) =
        center x i + q.2 / (1 + (if i ∈ A then k q.1 i else 0) * q.2)

theorem empty_chosen (x : Ordered m) (k : S → Fin m → ℂ) :
    ∃ F : PlaneFamily S, Chosen x k ∅ F := by
  let f : PlaneFamily S :=
    { move _ := id
      continuous := continuous_snd
      bijective _ := Function.bijective_id
      support := ⟨1,one_pos,fun _ _ _ => rfl⟩ }
  exact ⟨f,fun _ _ _ => rfl,fun i s => Eventually.of_forall fun q => by simp [f]⟩

variable [CompactSpace S] [T2Space S] {k : S → ℂ} {R : ℝ}
  (hk : Continuous k) (hr : 0 < R) (hb : ∀ s, ‖k s‖ < R)

def adjust (p : ℂ) : PlaneFamily S :=
  restrictFamily (single hk hr hb p) (single_infty hk hr hb p) (single_continuous hk hr hb p)
    ⟨‖p‖+1/R,by positivity,fun s z hz => single_far hk hr hb p s ((show 1/R ≤ ‖z‖ - ‖p‖ by
      linarith).trans (norm_sub_norm_le z p))⟩

theorem adjust_eq (p : ℂ) (s : S) (z : ℂ) :
    ((adjust hk hr hb p).move s z : TwoSphere) = single hk hr hb p s z :=
  finitePart_eq _ (single_infty hk hr hb p s) _

theorem adjust_far (p : ℂ) (s : S) {w : ℂ} (hw : 1/R ≤ ‖w-p‖) :
    (adjust hk hr hb p).move s w = w :=
  OnePoint.coe_injective ((adjust_eq hk hr hb p s w).trans (single_far hk hr hb p s hw))

theorem adjust_near (p : ℂ) (s : S) :
    ∀ᶠ q : S × ℂ in 𝓝 (s,0),
      (adjust hk hr hb p).move q.1 (p + q.2) = p + q.2 / (1 + k q.1 * q.2) := by
  have hp : 0 < 1/(2*R) := by positivity
  filter_upwards [continuousAt_snd.tendsto (Metric.closedBall_mem_nhds _ hp)] with q hq
  change q.2 ∈ Metric.closedBall _ _ at hq
  rw [Metric.mem_closedBall,dist_zero_right] at hq
  exact OnePoint.coe_injective ((adjust_eq hk hr hb p _ _).trans (single_near hk hr hb p _ hq))

theorem adjust_tendsto (p : ℂ) (s : S) :
    Tendsto (fun q : S × ℂ => (q.1,(adjust hk hr hb p).move q.1 (p + q.2) - p))
      (𝓝 (s,0)) (𝓝 (s,0)) := by
  let f := adjust hk hr hb p
  have c : Continuous fun q : S × ℂ => (q.1,f.move q.1 (p + q.2) - p) :=
    continuous_fst.prodMk ((f.continuous.comp (continuous_fst.prodMk
      (continuous_const.add continuous_snd))).sub continuous_const)
  have he : f.move s (p + 0) = p + 0 / (1 + k s * 0) :=
    (adjust_near hk hr hb p s).self_of_nhds
  have he' : f.move s (p+0) - p = 0 := by rw [he,zero_div,add_zero,sub_self]
  simpa only [he'] using (c.continuousAt (x := (s,0))).tendsto

theorem adjust_static (p : ℂ) {s : S} (hs : k s = 0) (z : ℂ) :
    (adjust hk hr hb p).move s z = z := by
  apply OnePoint.coe_injective
  rw [adjust_eq,single_frozen hk hr hb p s hs,Homeomorph.one_apply]

theorem adjust_other (p w : ℂ) (h : 1/R < ‖w-p‖) (s : S) :
    ∀ᶠ q : S × ℂ in 𝓝 (s,0), (adjust hk hr hb p).move q.1 (w + q.2) = w + q.2 := by
  have c : Continuous fun q : S × ℂ => ‖w + q.2 - p‖ :=
    ((continuous_const.add continuous_snd).sub continuous_const).norm
  filter_upwards [(c.continuousAt (x := (s,0))).eventually
    (lt_mem_nhds (show 1/R < ‖w+(0:ℂ)-p‖ by rwa [add_zero]))] with q hq
  exact adjust_far hk hr hb p q.1 (le_of_lt hq)

theorem add_chosen {x : Ordered m} {c : S → Fin m → ℂ} {A : Finset (Fin m)}
    {F : PlaneFamily S} {j : Fin m} (hj : j ∉ A) (h : Chosen x c A F)
    (hc : Continuous fun s => c s j) :
    ∃ G, Chosen x c (Insert.insert j A) G := by
  obtain ⟨r,hp,hd⟩ := Local.separation (ContinuousMap.const Unit x)
  let u : C(S,ℂ) := ⟨fun s => c s j,hc⟩
  let L := ‖u‖ + 1/r
  have hl : 0 < L := by unfold L; positivity
  have hmul : 1/L ≤ r := by
    rw [div_le_iff₀ hl,mul_comm]
    exact (div_le_iff₀ hp).mp (le_add_of_nonneg_left (norm_nonneg u))
  have hb' : ∀ s, ‖c s j‖ < L := fun s => (u.norm_coe_le_norm s).trans_lt
    (lt_add_of_pos_right _ (by positivity))
  let G := adjust hc hl hb' (center x j)
  refine ⟨F.comp G,?_,?_⟩
  · intro s hz z
    change F.move s (G.move s z) = z
    rw [h.1 s (fun i hi => hz i (Finset.mem_insert_of_mem hi))]
    exact adjust_static hc hl hb' _ (hz j (Finset.mem_insert_self _ _)) _
  intro i s
  by_cases e : i = j
  · subst i
    have hu := (adjust_tendsto hc hl hb' (center x j) s).eventually (h.2 j s)
    filter_upwards [hu,adjust_near hc hl hb' (center x j) s] with q hq hk'
    change F.move q.1 (G.move q.1 (center x j + q.2)) = _
    let d := G.move q.1 (center x j + q.2) - center x j
    change F.move q.1 (center x j + d) =
      center x j + d / (1 + (if j ∈ A then c q.1 j else 0) * d) at hq
    simp only [d,add_sub_cancel,ite_eq_right hj,zero_mul,add_zero,div_one] at hq
    rw [hq,ite_eq_left (Finset.mem_insert_self _ _)]
    exact hk'
  have hsep : 1/L < ‖center x i - center x j‖ :=
    hmul.trans_lt ((show r < 3*r by linarith).trans_le (hd () i j e))
  filter_upwards [h.2 i s,adjust_other hc hl hb' _ _ hsep s] with q hq he
  change F.move q.1 ((adjust hc hl hb' _).move q.1 (center x i + q.2)) = _
  rw [he,hq]
  simp [e]

theorem prescribe (x : Ordered m) (c : C(S,Fin m → ℂ)) :
    ∃ G : PlaneFamily S, (∀ s, (∀ i, c s i = 0) → ∀ z, G.move s z = z) ∧
      ∀ i s, ∀ᶠ q : S × ℂ in 𝓝 (s,0),
        G.move q.1 (center x i + q.2) = center x i + q.2 / (1 + c q.1 i * q.2) := by
  have hx (A : Finset (Fin m)) : ∃ F, Chosen x c A F := by
    induction A using Finset.induction_on with
    | empty => exact empty_chosen _ _
    | @insert j A hj ih =>
      obtain ⟨F,h⟩ := ih
      exact add_chosen hj h ((continuous_apply j).comp c.continuous)
  obtain ⟨F,hf,hg⟩ := hx Finset.univ
  exact ⟨F,fun s h => hf s (fun i _ => h i),fun i s => by
    simpa only [Finset.mem_univ,ite_true] using hg i s⟩

end Punctured.Bending

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
