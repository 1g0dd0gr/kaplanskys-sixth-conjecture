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

public import LeanK6.LinkInvariants.LinkGeometry.Meaning

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Geometry
open LinkApprox LinkLimit SphericalLinks Framing Regularization LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical ContDiff RealInnerProductSpace
variable {m n : ℕ} {s t u r a b d ε : ℝ} {I J : Type*} {l : Filter I} {k : Filter J}
    {C D B : Type} {S : Stereo} {L M : C1Link C E3}

open Ambient
variable {f : ℝ → E3}

theorem avg_same (f : ℝ → E3) : avg f 0 = f := funext (avg_zero f)

theorem continuous_avg_deriv (g : ContDiff ℝ 1 f) :
    Continuous (fun y : ℝ × ℝ => deriv (avg f y.1) y.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨r,t⟩
  by_cases p : r = 0
  · subst r
    have x : Tendsto (@Prod.snd ℝ ℝ) (𝓝 (0,t)) (𝓝 t) := continuous_snd.tendsto _
    have u : Tendsto (@Prod.fst ℝ ℝ) (𝓝 (0,t)) (𝓝 0) := continuous_fst.tendsto _
    have v := uniform_slope (f:=f) (F:=fun _ => f)
      (fun _ => g.differentiable one_ne_zero)
      (g.continuous_deriv_one.continuousAt.tendsto.comp tendsto_snd) x
      (show Tendsto (fun y : ℝ × ℝ => y.2 + y.1) (𝓝 (0,t)) (𝓝 t) by
        simpa only [add_zero] using x.add u)
    have w := (g.continuous_deriv_one.tendsto _).comp x
    change Tendsto _ _ (𝓝 (deriv (avg f 0) t))
    rw [avg_same]
    intro s hs
    change ∀ᶠ y : ℝ × ℝ in 𝓝 (0,t), deriv (avg f y.1) y.2 ∈ s
    filter_upwards [v.eventually hs,w.eventually hs] with y b m
    by_cases q : y.1 = 0
    · rw [q,avg_same]
      exact m
    change secantSlope f (deriv f t) y.2 (y.2+y.1) ∈ s at b
    have e : y.2 ≠ y.2+y.1 := fun e => q (by linarith)
    rw [secantSlope,ite_eq_right e,slope_def_module,add_sub_cancel_left] at b
    rw [(avg_deriv g.continuous q _).deriv]
    exact b
  have u := (continuous_fst (X:=ℝ) (Y:=ℝ)).continuousAt (x:=(r,t))
  refine (u.inv₀ p |>.smul (((g.continuous.comp (continuous_snd.add continuous_fst)).sub
    (g.continuous.comp continuous_snd)).continuousAt)).congr_of_eventuallyEq ?_
  filter_upwards [u.eventually_ne p] with y e
  exact (avg_deriv g.continuous e y.2).deriv

theorem vary_avg [TopologicalSpace I] {R : I → ℝ} (p : Continuous R)
    (q : ∀ i, Good (averaging L.curve (R i))) :
    Vary (fun i => (q i).link) :=
  ⟨fun c => continuous_avg (F:=fun _ => L.curve c)
      ((L.smooth c).continuous.comp continuous_snd) p,
    fun c => (continuous_avg_deriv (L.smooth c)).comp ((p.comp continuous_fst).prodMk continuous_snd)⟩

theorem continuous_rising (g : ContDiff ℝ 1 f) (n : deriv f t ≠ 0) :
    Rising l (fun _ => f) t := by
  let P : Probe := innerSL ℝ (deriv f t)
  have u : ∀ᶠ s in 𝓝 t, 0 < P (deriv f s) :=
    ((P.continuous.comp g.continuous_deriv_one).tendsto t).eventually
      (Ioi_mem_nhds (real_inner_self_pos.mpr n))
  obtain ⟨a,b,m,d⟩ := mem_nhds_iff_exists_Ioo_subset.mp u
  exact ⟨P,a,b,m,Eventually.of_forall fun _ => positive_derivative fun s hs =>
    ⟨g.differentiable one_ne_zero s,d hs⟩⟩

theorem constant_family [TopologicalSpace I] (L : C1Link C E3) :
    RegularFamily (fun _ : I => L.curve) :=
  ⟨fun c => (L.smooth c).continuous.comp continuous_snd,fun _ => L.periodic,fun _ => L.embedded,
    fun _ c t => continuous_rising (L.smooth c) (L.immersed c t)⟩

theorem link_eta {f : C → ℝ → E3} (h : Good f) (e : f = L.curve) : h.link = L := by
  subst f
  rfl

theorem smooth_meaning [Finite C] (L : C1Link C E3) (S : Stereo) (col : C → D) :
    meaning S L.curve col = kind S L col := by
  have u := (constant_family (I:=Unit) L).good
  obtain ⟨ε,e,m⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp u
  apply meaning_eq
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds e)] with r a b
  let R := fun t : unitInterval => r*t.val
  have p (t : unitInterval) : Good (averaging L.curve (R t)) := by
    have c : 0 < r := a
    rcases t.property.1.eq_or_lt with w|w
    · have g : R t = 0 := by rw [show R t = r*t.val from rfl,← w,mul_zero]
      rw [g,show averaging L.curve 0 = L.curve from funext fun c => avg_same _]
      exact ⟨L.periodic,L.smooth,L.immersed,L.embedded⟩
    exact m (show R t ∈ Ioo (0:ℝ) ε from ⟨mul_pos c w,
      lt_of_le_of_lt (mul_le_of_le_one_right c.le t.property.2) b⟩) ()
  have h := vary_avg (L:=L) (R:=R) (continuous_const.mul continuous_subtypeVal) p
  let : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have g := h.kind_eq S col 1 0
  have q : (p 0).link = L := link_eta (p 0) (by funext c t;simp [averaging,R,avg_zero])
  have y : Good (averaging L.curve r) := m (show r ∈ Ioo (0:ℝ) ε from ⟨a,b⟩) ()
  have j : (p 1).link = y.link := link_eta (p 1) (by simp [Good.link,R])
  rw [q,j] at g
  exact ⟨y,g⟩

end LeanK6.Divisibility.Geometry
end

