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

public import LeanK6.Rigidity.SphereActions.Period

@[expose] public section

set_option autoImplicit false

/-! §4.1. The labels in the twisted group exist over a neighborhood of every
stable sphere, whose open part is connected. For a limit of real spheres the
real part of this neighborhood is connected as well. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Filter
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo
open scoped Classical

/-- Functions which vary by the steps at the points of a set. -/
def Step.FlatOn {B G : Type*} [TopologicalSpace B] [Group G] (τ : Step B G) (f : B → G)
    (s : Set B) : Prop := ∀ u ∈ s, ∀ᶠ v in 𝓝 u, f v = f u * τ.val u v

variable {n r : ℕ} [NeZero r]

namespace Box
variable {c : Frame n r} {t₀ : Fin n → ℂ} (B : Box c t₀)

/-- The labels descend to the open spheres. -/
theorem exists_flat : ∃ f : Roots (n+2) r → Bar (n+2) r,
    (bars (n+2) r).FlatOn f (Roots.toStable ⁻¹' B.V) := by
  obtain ⟨p₀,hp₀⟩ := B.S_nonempty
  obtain ⟨F,hF,-⟩ := Step.exists_flat (τ := bars (n+2) r) B.root_continuous ⟨p₀,hp₀⟩ 1
  let f (u : Roots (n+2) r) : Bar (n+2) r := if h : ∃ p, B.root p = u then F h.choose else 1
  have hf (p : B.S) : f (B.root p) = F p := by
    have h : ∃ q, B.root q = B.root p := ⟨p,rfl⟩
    change (if h : ∃ q, B.root q = B.root p then F h.choose else 1) = _
    rw [dite_eq_left h]
    exact B.same hF h.choose_spec
  refine ⟨f,fun u hu => ?_⟩
  obtain ⟨p,rfl⟩ := B.exists_root hu
  let u := B.root p
  let σ (v : Roots (n+2) r) : (Fin n → ℂ) × ℂ :=
    (fun k => p.val.1 k + Complex.log (c.coord v.toStable.val (c.peak.succAbove k) /
      c.coord u.toStable.val (c.peak.succAbove k)),
      p.val.2 + Complex.log (v.w c.peak.castSucc c.peak.succ / u.w c.peak.castSucc c.peak.succ))
  have nz := u.ne c.peak.castSucc c.peak.succ Fin.castSucc_lt_succ.ne
  have start : σ u = p.val := by
    refine Prod.ext (funext fun k => ?_) ?_
    · change p.val.1 k + Complex.log _ = _
      rw [div_self (coord_ne u k),Complex.log_one,add_zero]
    · change p.val.2 + Complex.log _ = _
      rw [div_self nz,Complex.log_one,add_zero]
  have logc {g : Roots (n+2) r → ℂ} (hg : ContinuousAt g u) (h0 : g u ≠ 0) :
      ContinuousAt (fun v => Complex.log (g v / g u)) u := by
    refine ContinuousAt.clog (hg.div_const _) ?_
    rw [div_self h0]
    exact Complex.one_mem_slitPlane
  have cont : ContinuousAt σ u := by
    refine ContinuousAt.prodMk (continuousAt_pi.mpr fun k => ?_) ?_
    · refine continuousAt_const.add (logc ?_ (coord_ne u k))
      exact (continuousAt_pi.mp (ContinuousAt.comp (f := Roots.toStable)
        (Frame.coord_continuousAt (B.root_region p)) Roots.toStable_continuous.continuousAt)) _
    · exact continuousAt_const.add (logc (Roots.w_continuous _ _).continuousAt nz)
  have near : ∀ᶠ q in 𝓝 p.val, ∃ h : q ∈ B.S,
      F ⟨q,h⟩ = F p * (bars (n+2) r).val (B.root p) (B.root ⟨q,h⟩) := by
    have h := B.S_open.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds (hF p)
    filter_upwards [h] with q hq
    obtain ⟨q',h',rfl⟩ := hq
    exact ⟨q'.property,h'⟩
  rw [← start] at near
  have back : ∀ᶠ v in 𝓝 u, v.toStable ∈ B.V :=
    (Roots.toStable_continuous.tendsto u).eventually (B.V_open.mem_nhds (B.root_mem p))
  filter_upwards [cont.eventually near,back] with v hv hV
  obtain ⟨h,e⟩ := hv
  have rv : B.root ⟨σ v,h⟩ = v := by
    refine B.root_eq hV _ (fun k => ?_) ?_
    · change Complex.exp (p.val.1 k + Complex.log _) = _
      rw [Complex.exp_add,Complex.exp_log (div_ne_zero (coord_ne v k) (coord_ne u k)),
        ← B.root_coord p k]
      exact mul_div_cancel₀ _ (coord_ne u k)
    · change Complex.exp (p.val.2 + Complex.log _) = _
      rw [Complex.exp_add,Complex.exp_log (div_ne_zero (v.ne _ _ Fin.castSucc_lt_succ.ne) nz),
        ← B.root_peak p]
      exact mul_div_cancel₀ _ nz
  have e' := hf ⟨σ v,h⟩
  rw [e,rv] at e'
  rw [hf p]
  exact e'

end Box

section Positive

/-- A sphere with real marks in increasing order and positive roots. -/
def Positive {m r : ℕ} (u : Roots m r) : Prop :=
  ∀ i j, i < j → 0 < (u.w i j).re ∧ (u.w i j).im = 0

omit [NeZero r] in
theorem positive_iff {w : ℂ} (hw : w ≠ 0) : 0 < w.re ∧ w.im = 0 ↔ w.arg = 0 := by
  rw [Complex.arg_eq_zero_iff]
  constructor
  · exact fun h => ⟨h.1.le,h.2⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨lt_of_le_of_ne h₁ fun e => hw (Complex.ext e.symm h₂),h₂⟩

theorem Positive.principal {m : ℕ} {u : Roots m r} (h : Positive u) : Principal u := by
  intro i j hij
  have a := (positive_iff (u.ne i j hij.ne)).mp (h i j hij)
  rw [Narrow,a,mul_zero]
  exact ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩

/-- Near a positive sphere the principal roots with positive powers are positive. -/
theorem arg_clopen {w₀ : ℂ} (h₀ : 0 < w₀.re ∧ w₀.im = 0) :
    ∀ᶠ w : ℂ in 𝓝 w₀, ∀ x : ℝ, 0 < x → w ^ r = (x : ℂ) → 0 < w.re ∧ w.im = 0 := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos r)
  have n₀ : w₀ ≠ 0 := by
    rintro rfl
    exact lt_irrefl _ h₀.1
  have a₀ : w₀.arg = 0 := (positive_iff n₀).mp h₀
  have slit : w₀ ∈ Complex.slitPlane := Or.inl h₀.1
  have c : ContinuousAt (fun w : ℂ => (r : ℝ) * w.arg) w₀ :=
    continuousAt_const.mul (Complex.continuousAt_arg slit)
  have v : (r : ℝ) * w₀.arg = 0 := by rw [a₀,mul_zero]
  have e₁ := c.eventually (lt_mem_nhds (show -(Real.pi/2) < (r : ℝ) * w₀.arg by
    rw [v]; linarith [Real.pi_pos]))
  have e₂ := c.eventually (gt_mem_nhds (show (r : ℝ) * w₀.arg < Real.pi/2 by
    rw [v]; linarith [Real.pi_pos]))
  filter_upwards [e₁,e₂,isOpen_ne.mem_nhds n₀] with w h₁ h₂ hw x hx e
  have n : Narrow r w := ⟨h₁,h₂.le⟩
  have a := n.arg hw
  rw [e,Complex.arg_ofReal_of_nonneg hx.le] at a
  refine (positive_iff hw).mpr ?_
  rcases mul_eq_zero.mp a.symm with h | h
  · exact absurd h hr.ne'
  · exact h

end Positive

namespace Box
variable {c : Frame n r} {t₀ : Fin n → ℂ} (B : Box c t₀)

omit [NeZero r] in
theorem exp_real {z : ℂ} (hz : z.im = 0) : Complex.exp z = (Real.exp z.re : ℝ) := by
  rw [Complex.ofReal_exp]
  congr 1
  exact Complex.ext (Complex.ofReal_re _).symm (hz.trans (Complex.ofReal_im _).symm)

omit [NeZero r] in
theorem real_ext {z : ℂ} (hz : z.im = 0) : z = (z.re : ℂ) :=
  Complex.ext (Complex.ofReal_re _).symm (hz.trans (Complex.ofReal_im _).symm)

theorem positive_coord {u : Roots (n+2) r} (hu : Positive u) (k : Fin n) :
    ∃ x : ℝ, 0 < x ∧ c.coord u.toStable.val (c.peak.succAbove k) = x := by
  change ∃ x : ℝ, 0 < x ∧ c.coord u.ratio _ = x
  rw [c.coord_ratio u (Fin.succAbove_ne _ _)]
  obtain ⟨a₁,a₂⟩ := hu _ _ (Fin.castSucc_lt_succ (i := c.peak.succAbove k))
  obtain ⟨b₁,b₂⟩ := hu _ _ (Fin.castSucc_lt_succ (i := c.parent (c.peak.succAbove k)))
  refine ⟨_,div_pos a₁ b₁,?_⟩
  rw [Complex.ofReal_div,← real_ext a₂,← real_ext b₂]

/-- The real logarithms. -/
def line : Set ((Fin n → ℂ) × ℂ) := {p | p ∈ B.S ∧ (∀ k, (p.1 k).im = 0) ∧ p.2.im = 0}

theorem line_convex : Convex ℝ B.line := by
  intro p hp q hq a b ha hb hab
  refine ⟨B.S_convex hp.1 hq.1 ha hb hab,fun k => ?_,?_⟩
  · change (a • p.1 k + b • q.1 k).im = 0
    rw [Complex.add_im,Complex.smul_im,Complex.smul_im,hp.2.1,hq.2.1,smul_zero,smul_zero,add_zero]
  · change (a • p.2 + b • q.2).im = 0
    rw [Complex.add_im,Complex.smul_im,Complex.smul_im,hp.2.2,hq.2.2,smul_zero,smul_zero,add_zero]

theorem line_pow (p : B.S) (hp : p.val ∈ B.line) {i j : Fin (n+2)} (h : i < j) :
    ∃ x : ℝ, 0 < x ∧ (B.root p).w i j ^ r = x := by
  have full_real (a : Fin (n+1)) : ∃ x : ℝ, 0 < x ∧ full c p.val a = x := by
    rcases Fin.eq_self_or_eq_succAbove c.peak a with rfl | ⟨b,rfl⟩
    · exact ⟨1,one_pos,by rw [full,c.extend_peak,Complex.ofReal_one]⟩
    · exact ⟨_,Real.exp_pos _,by rw [full,c.extend_apply,exp_real (hp.2.1 b)]⟩
  choose x hx ex using full_real
  have cl (a : Fin (n+1)) : climb c.order (full c p.val) c.peak a =
      ((climb c.order x c.peak a : ℝ) : ℂ) := by
    unfold climb
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun b _ => ex b
  have cp (a : Fin (n+1)) : 0 < climb c.order x c.peak a := Finset.prod_pos fun b _ => hx b
  refine ⟨∑ a ∈ gaps i j, (Real.exp p.val.2.re * climb c.order x c.peak a) ^ r,
    Finset.sum_pos (fun a _ => pow_pos (mul_pos (Real.exp_pos _) (cp a)) r) ⟨_,top_mem c.order h⟩,?_⟩
  rw [← Roots.conf_sub _ h.le,B.conf_gaps p h.le,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.ofReal_pow,Complex.ofReal_mul,cl,exp_real hp.2.2]

/-- The positive spheres near a limit of positive spheres are connected. -/
theorem positive_connected (h₀ : ∀ k, 0 ≤ (t₀ k).re ∧ (t₀ k).im = 0) :
    IsPreconnected (Roots.toStable ⁻¹' B.V ∩ {u : Roots (n+2) r | Positive u}) := by
  let L := {p : B.S // p.val ∈ B.line}
  have : PreconnectedSpace L := by
    have h₁ : PreconnectedSpace B.line := Subtype.preconnectedSpace B.line_convex.isPreconnected
    let e : B.line → L := fun p => ⟨⟨p.val,p.property.1⟩,p.property⟩
    have he : Continuous e := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtypeVal _) _
    have s : Function.Surjective e := fun p => ⟨⟨p.val.val,p.property⟩,rfl⟩
    refine ⟨?_⟩
    rw [← s.range_eq]
    exact isPreconnected_range he
  let g : L → Roots (n+2) r := fun p => B.root p.val
  have hg : Continuous g := B.root_continuous.comp continuous_subtypeVal
  have onto (u : Roots (n+2) r) (hu : u.toStable ∈ B.V) (hp : Positive u) : ∃ p : L, g p = u := by
    choose x hx ex using fun k => positive_coord (c := c) hp k
    obtain ⟨y₁,y₂⟩ := hp _ _ (Fin.castSucc_lt_succ (i := c.peak))
    let q : (Fin n → ℂ) × ℂ := (fun k => ((Real.log (x k) : ℝ) : ℂ),
      ((Real.log (u.w c.peak.castSucc c.peak.succ).re : ℝ) : ℂ))
    have hq : q ∈ B.S := fun k => (B.d k).real (h₀ k).1 (h₀ k).2 _ (hx k) (by
      rw [← ex k]
      exact hu.2 k)
    refine ⟨⟨⟨q,hq⟩,hq,fun k => Complex.ofReal_im _,Complex.ofReal_im _⟩,
      B.root_eq hu ⟨q,hq⟩ (fun k => ?_) ?_⟩
    · change Complex.exp ((Real.log (x k) : ℝ) : ℂ) = _
      rw [← Complex.ofReal_exp,Real.exp_log (hx k),ex k]
    · change Complex.exp ((Real.log _ : ℝ) : ℂ) = _
      rw [← Complex.ofReal_exp,Real.exp_log y₁,← real_ext y₂]
  let A : Set L := {p | Positive (g p)}
  have wc (i j : Fin (n+2)) : Continuous fun p => (g p).w i j := (Roots.w_continuous i j).comp hg
  have cl : IsClopen A := by
    constructor
    · have e : A = ⋂ i, ⋂ j, ⋂ (_ : i < j), {p | 0 ≤ ((g p).w i j).re ∧ ((g p).w i j).im = 0} := by
        ext p
        simp only [A,Positive,Set.mem_setOf_eq,Set.mem_iInter]
        refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun h => ?_
        rw [positive_iff ((g p).ne i j h.ne),Complex.arg_eq_zero_iff]
      rw [e]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
      exact (isClosed_le continuous_const (Complex.continuous_re.comp (wc i j))).inter
        (isClosed_eq (Complex.continuous_im.comp (wc i j)) continuous_const)
    · rw [isOpen_iff_mem_nhds]
      intro p hp
      have ev : ∀ᶠ q in 𝓝 p, ∀ i j, i < j → 0 < ((g q).w i j).re ∧ ((g q).w i j).im = 0 := by
        refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun h => ?_
        filter_upwards [((wc i j).tendsto p).eventually (arg_clopen (r := r) (hp i j h))] with q hq
        obtain ⟨x,hx,e⟩ := B.line_pow q.val q.property h
        exact hq x hx e
      exact ev
  have eq : Roots.toStable ⁻¹' B.V ∩ {u : Roots (n+2) r | Positive u} = g '' A := by
    ext u
    constructor
    · rintro ⟨h₁,h₂⟩
      obtain ⟨p,rfl⟩ := onto u h₁ h₂
      exact ⟨p,h₂,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨B.root_mem _,hp⟩
  rw [eq]
  refine IsPreconnected.image ?_ g hg.continuousOn
  rcases isClopen_iff.mp cl with h | h
  · rw [h]; exact isPreconnected_empty
  · rw [h]; exact isPreconnected_univ

end Box

section Small

/-- Boxes are arbitrarily small neighborhoods. -/
theorem exists_box {c : Frame n r} {y : Stable (n+2) r} (hy : y ∈ c.region)
    {N : Set (Stable (n+2) r)} (hN : N ∈ 𝓝 y) :
    ∃ B : Box c (fun k => c.coord y.val (c.peak.succAbove k)), y ∈ B.V ∧ B.V ⊆ N := by
  let e := c.chart y
  have hy' : y ∈ e.source := hy
  have ht : e y ∈ e.target := e.map_source hy'
  have back : e.symm (e y) = y := e.left_inv hy'
  have near : e.target ∩ e.symm ⁻¹' N ∈ 𝓝 (e y) := by
    refine Filter.inter_mem (e.open_target.mem_nhds ht) ?_
    refine (e.continuousAt_symm ht).preimage_mem_nhds ?_
    rwa [back]
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp near
  choose d hd using fun k => exists_disc (e y k) hε
  have inside (t : Fin n → ℂ) (h : ∀ k, t k ∈ (d k).V) : t ∈ e.target ∩ e.symm ⁻¹' N :=
    sub ((dist_pi_lt_iff hε).mpr fun k => hd k (h k))
  refine ⟨⟨d,fun t h => (inside t h).1⟩,⟨hy,fun k => (d k).center⟩,?_⟩
  rintro v ⟨h₁,h₂⟩
  have q := (inside (e v) h₂).2
  rwa [Set.mem_preimage,e.left_inv h₁] at q

end Small
end LeanK6.PeriodMaps.Spheres
end
