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
public import LeanK6.SphereIntegrality.FamiliesOfForms.ShortGap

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
open Metric Set Module ComplexAnalysis
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace FormFamily
variable {A : FormFamily E} {x y p : E}

namespace Data
namespace Cylinder
variable {D : Data A} {Z : D.Cylinder p} {R : Axes} {a b c d ε : ℝ} {z : ℂ}

def obstacles (Z : D.Cylinder p) (x : E) :=
  zeros (fiber (D.det ∘ Z.q) x) 0 (5*Z.r)

theorem disc (h : x ∈ ball p Z.δ) : Tube (D.det ∘ Z.q) x 0 (5*Z.r) := by
  refine ⟨by linarith [Z.rp],?_,?_⟩
  · intro z m
    rw [mem_closedBall,dist_zero_right] at m
    exact (D.hol_det (Z.inside x h z m).1).comp (f := Z.q) (x := (x,z)) (shift_hol _ _)
  intro z m
  rw [mem_sphere,dist_zero_right] at m
  exact (Z.rim _ h z (by linarith [Z.rp]) m.le).1.self_of_nhds.1.1.2

theorem center (Z : D.Cylinder p) : p ∈ ball p Z.δ := mem_ball_self Z.dp

theorem centered (Z : D.Cylinder p) : ∀ z ∈ closedBall (0 : ℂ) (5*Z.r),
    (D.det ∘ Z.q) (p,z) = 0 → z = 0 := by
  intro z m e
  rw [mem_closedBall,dist_zero_right] at m
  exact by_contra fun n => (Z.axis z n m).self_of_nhds.1.1.1.2 e

theorem obstacle (h : x ∈ ball p Z.δ) :
    z ∈ Z.obstacles x ↔ z ∈ closedBall (0:ℂ) (5*Z.r) ∧ D.det (Z.q (x,z)) = 0 :=
  (disc h).disc.mem

theorem small (h : x ∈ ball p Z.δ) (m : z ∈ Z.obstacles x) : ‖z‖ < Z.r := by
  obtain ⟨u,v⟩ := (obstacle h).mp m
  rw [mem_closedBall,dist_zero_right] at u
  exact lt_of_not_ge fun l => (Z.rim x h z l u).1.self_of_nhds.1.1.2 v

theorem at_iff (h : x ∈ ball p Z.δ) (m : ‖z‖ ≤ 5*Z.r) :
    (x,z) ∈ D.locus Z.q ↔ z ∉ Z.obstacles x := by
  rw [obstacle h,and_iff_right (mem_closedBall.mpr (by rwa [dist_zero_right]))]
  exact ⟨fun t => t.1.2,fun t => ⟨⟨(Z.inside _ h z m).1,t⟩,shift_hol _ _⟩⟩

theorem crosses_iff (h : x ∈ ball p Z.δ) (k : |a| ≤ 2*Z.r) (R : Axes) :
    Z.crosses R x a ↔ ∀ z ∈ Z.obstacles x, R.X z ≠ a := by
  rw [crosses,R.seg]
  constructor
  · rintro l z n rfl
    have e : |R.Y z| ≤ 2*Z.r := (R.yb z).trans (by linarith [small h n,Z.rp])
    have t := l (mem_image_of_mem _ (Z.in_column.mpr e))
    rw [Axes.mark,R.ab] at t
    exact t.1.2 ((obstacle h).mp n).2
  rintro d _ ⟨b,u,rfl⟩
  exact (at_iff h (box R k (Z.in_column.mp u))).mpr fun v => d _ v (R.X_at ..)

structure Routed (Z : D.Cylinder p) (R : Axes) (x : E) : Prop where
  inside : x ∈ ball p Z.δ
  separated : InjOn R.X (Z.obstacles x)
  clear : ∀ a : ℝ, |a| < 2*Z.r → Z.crosses R x a → Z.clear R x a

variable [FiniteDimensional ℂ E]

theorem routed_sweep {ι : Type} [Fintype ι] {b : ℝ}
    {v : ℝ → E} {w : ι → ℝ → ℂ}
    (g : Continuous v) (j : v 0 = p)
    (h : Sweep (fun i t => R.X (w i t)) (2*Z.r) b)
    (k : ∀ s ∈ Ioo 0 b, v s ∈ ball p Z.δ ∧ ∀ z, z ∈ Z.obstacles (v s) ↔ ∃ i, w i s = z)
    {s : ℝ} (u : s ∈ Ioo 0 b) : Z.Routed R (v s) := by
  have f (t : ℝ) (m : t ∈ Ioo 0 b) (x : ℝ) (a : |x| < 2*Z.r) :
      Z.crosses R (v t) x ↔ FreeLine (fun i r => R.X (w i r)) t x := by
    rw [crosses_iff (k _ m).1 a.le]
    refine ⟨fun o i => o _ (((k _ m).2 _).mpr ⟨i,rfl⟩),?_⟩
    intro o z d
    obtain ⟨i,rfl⟩ := ((k _ m).2 _).mp d
    exact o i
  refine ⟨(k _ u).1,?_,?_⟩
  · intro a ha d hd eq
    obtain ⟨i,rfl⟩ := ((k _ u).2 _).mp ha
    obtain ⟨j,rfl⟩ := ((k _ u).2 _).mp hd
    rw [(h.state _ u).1 (show R.X (w i s) = R.X (w j s) from eq)]
  intro a m n y l
  apply norm_le_zero_iff.mp
  apply le_of_forall_pos_le_add
  intro ε pε
  rw [zero_add]
  let P := fun t : ℝ × ℝ => Z.agrees R (v t.1) t.2 (fun z => ‖z‖ ≤ ε)
  suffices P (s,a) from this y l
  apply h.propagate (P := P) _ _ u m ((f s u a m).mp n)
  · have d : Tendsto (fun t : ℝ × ℝ => (v t.1,t.2)) (𝓝 (0,0)) (𝓝 (p,0)) := by
      rw [← j]
      exact ((g.comp continuous_fst).prodMk continuous_snd).tendsto _
    filter_upwards [d.eventually (Z.agree_small R pε)] with t q h r z using
      q ((f _ h _ r).mpr z)
  intro t r x u a
  have d : Continuous (fun t : ℝ × ℝ => R.mark (v t.1) t.2 0) := by
    unfold Axes.mark Axes.atXY
    fun_prop
  exact (d.tendsto (t,x)).eventually
    (agrees_near ((f t r x u).mpr a) (k _ r).1 u.le (fun z => ‖z‖ ≤ ε))


theorem routed_freq (Z : D.Cylinder p) (v : E) :
    ∃ᶠ y in 𝓝[≠] (0:ℂ), ∃ R : Axes, Z.Routed R (p+y • v) := by
  let L := fun t : ℂ => p+t • v
  have m : L 0 = p := by simp [L]
  have h := (disc Z.center).pull (ray_hol p v 0) m
  obtain ⟨e,I,t,d,k,n⟩ := h.power (fun z j => by
    simpa only [zero_smul,add_zero] using Z.centered z j)
  obtain ⟨u,u₁,a⟩ := direction_free k.hol (k.labels.mono fun _ l => l.1)
  let R : Axes := ⟨u,u₁⟩
  let w := fun i s => d i (s:ℝ)
  let c := positions u d
  let y := fun s : ℝ => L ((s:ℂ)^e)
  have g : Continuous y := by unfold y L; fun_prop
  have y₀ : y 0 = p := by simp [y,zero_pow k.pos.ne',m]
  obtain ⟨j,r⟩ := positions_near k.hol n u
  have l (i) : Tendsto (c i) (𝓝 0) (𝓝 0) := by
    simpa only [c,j] using (r.self_of_nhds i).tendsto
  have t₀ : ∀ᶠ s in 𝓝 (0:ℝ), y s ∈ ball p Z.δ :=
    g.continuousAt.eventually (isOpen_ball.eventually_mem (show y 0 ∈ _ from y₀.symm ▸ Z.center))
  have b : ∀ᶠ s in 𝓝[>] (0:ℝ),
      (Function.Injective (fun i => c i s) ∧ ∀ i, ContinuousAt (c i) s ∧ |c i s| < 2*Z.r) ∧
      y s ∈ ball p Z.δ ∧ ∀ z, z ∈ Z.obstacles (y s) ↔ ∃ i, w i s = z := by
    have d (i) : ∀ᶠ s in 𝓝 (0:ℝ), |c i s| < 2*Z.r :=
      (l i).abs.eventually (gt_mem_nhds (by simpa using Z.pos))
    filter_upwards [a,mem_nhdsWithin_of_mem_nhds r,mem_nhdsWithin_of_mem_nhds t₀,
      mem_nhdsWithin_of_mem_nhds (eventually_all.mpr d),positive_axis.eventually k.labels]
      with s b h m f q using ⟨⟨b,fun i => ⟨h i,f i⟩⟩,m,q.2⟩
  obtain ⟨δ,pδ,q⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp b)
  have o (s) (k : s ∈ Ioo 0 δ) := q (y := s) (by
    rw [Real.dist_eq,sub_zero,abs_of_pos k.1]; exact k.2) k.1
  have sw : Sweep c (2*Z.r) δ := ⟨Z.pos,pδ,l,fun _ l => (o _ l).1⟩
  apply ((power_puncture k.pos).comp positive_axis).frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pδ)] with s i j
  exact ⟨R,routed_sweep (Z := Z) (R := R) (w := w) g y₀ sw (fun _ l => (o _ l).2) ⟨i,j⟩⟩

end Cylinder
end Data
end FormFamily

end Tilt
end SphereIntegrality
end
