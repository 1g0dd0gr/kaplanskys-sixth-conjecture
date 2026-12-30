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
public import LeanK6.SphereIntegrality.LocalDecompositions.Align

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
open Module Finset HarmonicMaps
variable {K W ι X : Type} [NormedField K] [IsUltrametricDist K] [AddCommGroup W]
  [Module K W] [Fintype ι] {n : ℕ} {L : Filter X}

def NearNorm (F : X → Bld K W n) (L : Filter X) (N : Bld K W n) : Prop :=
  ∀ ε > 0, ∀ᶠ x in L, ∀ u, u ≠ 0 → |logN (F x) u - logN N u| ≤ ε

variable {F G : X → Bld K W n} {N M : Bld K W n}

omit [IsUltrametricDist K] in
theorem NearNorm.map {Y : Type} {l : Filter Y} {a : Y → X}
    (h : NearNorm F L N) (t : Tendsto a l L) : NearNorm (F ∘ a) l N :=
  fun ε he => t.eventually (h ε he)

omit [IsUltrametricDist K] in
theorem NearNorm.congr (h : NearNorm F L N) (e : F =ᶠ[L] G) : NearNorm G L N := by
  intro ε he
  filter_upwards [h ε he,e] with x hx ex
  rwa [← ex]

theorem NearNorm.unique [L.NeBot] (h : NearNorm F L N) (g : NearNorm F L M) : N = M := by
  apply Subtype.ext
  funext u
  by_cases hu : u = 0
  · rw [hu,mag_zero,mag_zero]
  apply Real.log_injOn_pos (mag_pos _ hu) (mag_pos _ hu)
  change logN N u = logN M u
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  by_contra e
  have t := lt_of_le_of_ne' (abs_nonneg _) e
  have d := div_pos t (show (0:ℝ)<3 by norm_num)
  obtain ⟨x,a,b⟩ := ((h _ d).and (g _ d)).exists
  rcases abs_le.mp (a u hu) with ⟨a₁,a₂⟩
  rcases abs_le.mp (b u hu) with ⟨b₁,b₂⟩
  rcases le_total (logN N u) (logN M u) with r|r
  · rw [abs_of_nonpos (sub_nonpos.mpr r)] at t a₁ a₂ b₁ b₂
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr r)] at t a₁ a₂ b₁ b₂
    linarith

theorem NearNorm.stable (h : NearNorm F L N) (T : W →ₗ[K] W)
    (e : ∀ u, u ≠ 0 → N.val (T u) < N.val u) :
    ∀ᶠ x in L, ∀ u, u ≠ 0 → (F x).val (T u) < (F x).val u := by
  obtain ⟨b,p,eq⟩ := N.2
  have bnd (i : Fin n) : ∀ᶠ d : ℝ in 𝓝[>] 0, N.val (T (b i)) < Real.exp (-3*d) * N.val (b i) := by
    have c : Continuous (fun d : ℝ => Real.exp (-3*d) * N.val (b i)) := by fun_prop
    exact ((c.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto).eventually
      (lt_mem_nhds (by simpa using e _ (b.ne_zero i)))
  have p₀ : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,ok⟩ := (p₀.and (eventually_all.mpr bnd)).exists
  have bound (u : W) : N.val (T u) ≤ Real.exp (-3*d) * N.val u := by
    conv_lhs => rw [← b.sum_repr u,map_sum]
    refine mag_sum _ (mul_nonneg (Real.exp_pos _).le (mag_nonneg _ _)) fun i _ => ?_
    rw [map_smul,mag_smul]
    refine (mul_le_mul_of_nonneg_left (ok i).le (norm_nonneg _)).trans ?_
    rw [mul_left_comm,eq,wnorm_basis]
    exact mul_le_mul_of_nonneg_left (coord_le b p u i) (Real.exp_pos _).le
  filter_upwards [h d hd] with x hx u hu
  by_cases z : T u = 0
  · rw [z,mag_zero]
    exact mag_pos _ hu
  have m := Real.log_le_log (mag_pos N z) (bound u)
  rw [Real.log_mul (Real.exp_pos _).ne' (mag_pos N hu).ne',Real.log_exp] at m
  apply (Real.log_lt_log_iff (mag_pos _ z) (mag_pos _ hu)).mp
  change logN N (T u) ≤ -3*d + logN N u at m
  change logN (F x) (T u) < logN (F x) u
  linarith [abs_le.mp (hx u hu), abs_le.mp (hx _ z)]

namespace Pieces
variable {D Q : Pieces K W ι}

theorem Matches.near (e : D.Matches Q N) (h : NearNorm F L N) :
    ∀ᶠ x in L, D.Matches Q (F x) := by
  have t (i j : ι) : ∀ᶠ x in L, i ≠ j → ∀ u, u ≠ 0 →
      (F x).val (Q.atIndex j (D.atIndex i u)) < (F x).val u := by
    by_cases p : i = j
    · exact .of_forall fun _ ne => False.elim (ne p)
    exact (h.stable ((Q.atIndex j).comp (D.atIndex i)) (e i j p)).mono fun _ k _ => k
  exact eventually_all.mpr fun i => eventually_all.mpr fun j => t i j

theorem Ortho.log_bound (h : D.Ortho N) (g : D.Ortho M) (c : ℝ)
    (b : ∀ i u, u ∈ D.space i → u ≠ 0 → logN M u-logN N u ≤ c)
    (u : W) (hu : u ≠ 0) : logN M u-logN N u ≤ c := by
  obtain ⟨i,e⟩ := g.peak hu
  have ne := active_ne hu e
  have f := b i _ (D.mem _ _) ne
  have k := logN_mono N ne (h i u)
  have eq : logN M (D.atIndex i u) = logN M u := congrArg Real.log e
  linarith

theorem Ortho.log_abs (h : D.Ortho N) (g : D.Ortho M) (c : ℝ)
    (b : ∀ i u, u ∈ D.space i → u ≠ 0 → |logN M u-logN N u| ≤ c)
    (u : W) (hu : u ≠ 0) : |logN M u-logN N u| ≤ c := by
  refine abs_le.mpr ⟨?_,h.log_bound g c (fun i v m e => (abs_le.mp (b i v m e)).2) u hu⟩
  have r := g.log_bound h c (fun i v m e => (abs_le.mp (by rw [abs_sub_comm];exact b i v m e)).2) u hu
  linarith

end Pieces


theorem NearNorm.step (h : NearNorm F L N) {D : Pieces K W ι} {p : X → ι → ℝ}
    (small : ∀ i, Tendsto (fun x => p x i) L (𝓝 0))
    (k : ∀ᶠ x in L, D.Ortho (F x) ∧ D.Ortho (G x) ∧ D.Shifts (F x) (G x) (p x)) :
    NearNorm G L N := by
  intro ε he
  have ev (i : ι) : ∀ᶠ x in L, |p x i| < ε/2 :=
    (small i).abs.eventually (gt_mem_nhds (by rw [abs_zero]; exact half_pos he))
  filter_upwards [k,h _ (half_pos he),eventually_all.mpr ev] with x hx hz hp u hu
  have g := hx.1.log_abs hx.2.1 (ε/2) (fun i w hw ne => by
    rw [hx.2.2.log hw ne,add_sub_cancel_left]
    exact (hp i).le) u hu
  exact (abs_sub_le _ _ _).trans ((add_le_add g (hz u hu)).trans_eq (add_halves ε))

theorem NearNorm.agree {D Q : Pieces K W ι} {H : X → Bld K W n} {p : X → ι → ℝ}
    (h : NearNorm F L N) (e : D.Matches Q N)
    (small : ∀ i, Tendsto (fun x => p x i) L (𝓝 0))
    (k : ∀ᶠ x in L, Q.Ortho (F x) ∧ Q.Ortho (G x) ∧ Q.Shifts (F x) (G x) (p x))
    (l : ∀ᶠ x in L, D.Ortho (H x) ∧ D.Shifts (F x) (H x) (p x)) : G =ᶠ[L] H := by
  filter_upwards [e.near h,e.near (h.step small k),k,l] with x f g h' l'
  exact f.agree g h'.2.1 l'.1 h'.2.2 l'.2

end Tilt
end SphereIntegrality
end
