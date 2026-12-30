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
public import LeanK6.SphereIntegrality.ComplexAnalysis.Arc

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
open Metric Set Module
open scoped Classical ContDiff
namespace ComplexAnalysis
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
variable {x y z : E} {U : Set E} {f : E → ℂ}

theorem complex_convex (h : Convex ℝ U) (x y : E) :
    Convex ℝ ((fun z : ℂ => x + z • (y-x)) ⁻¹' U) := by
  intro a l b r u v p q e
  have d := h (show x + a • (y-x) ∈ U from l) (show x + b • (y-x) ∈ U from r) p q e
  rw [smul_add,smul_add,add_add_add_comm,← add_smul,e,one_smul,
    ← smul_assoc,← smul_assoc,← add_smul] at d
  exact d

theorem detour_piece {V : Set ℂ} {g : ℂ → ℂ} (o : IsOpen V) (c : Convex ℝ V)
    (h : ∀ z ∈ V, Hol g z) (a : 0 ∈ V)
    {b : ℂ} (m : b ∈ V) (r : g b ≠ 0) (e : b.im = 0) :
    ∀ᶠ z : ℂ in 𝓝 0, z.im ≠ 0 → ∀ w ∈ segment ℝ z b, w ∈ V ∧ g w ≠ 0 := by
  let L := fun z : ℂ => fun u : ℝ => z + u • (b-z)
  have t (u : ℝ) (d : u ∈ Icc (0:ℝ) 1) : L 0 u ∈ V := by
    have l := c.segment_subset a m
    rw [segment_eq_image'] at l
    exact l ⟨u,d,rfl⟩
  have n (u : ℝ) (d : u ∈ Icc (0:ℝ) 1) :
      ∀ᶠ z in 𝓝[≠] (L 0 u), g z ≠ 0 := by
    rcases (h _ (t _ d)).analytic.eventually_eq_zero_or_eventually_ne_zero with k|k
    · exact (r (Hol.ident c h (t _ d) m k)).elim
    exact k
  have v : ∀ᶠ z in 𝓝 (0:ℂ), ∀ u ∈ Icc (0:ℝ) 1, z.im ≠ 0 → L z u ∈ V ∧ g (L z u) ≠ 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun z u => z.im ≠ 0 → L z u ∈ V ∧ g (L z u) ≠ 0)
    intro u d
    have w : Continuous L.uncurry := by unfold Function.uncurry L; fun_prop
    have k := w.tendsto (0,u)
    filter_upwards [k.eventually (o.eventually_mem (t u d)),
      k.eventually (eventually_nhdsWithin_iff.mp (n u d))] with z p j l
    refine ⟨p,?_⟩
    by_cases b0 : z.2 = 1
    · simpa [L,b0] using r
    apply j
    intro y
    have q := congrArg Complex.im (show L z.1 z.2 = L 0 u from y)
    simp only [L,Complex.add_im,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.sub_im,e,Complex.zero_im,zero_mul,add_zero,sub_zero,zero_sub,
      mul_zero] at q
    exact (mul_ne_zero (sub_ne_zero.mpr (Ne.symm b0)) l) (by linarith)
  filter_upwards [v] with z k l
  rw [segment_eq_image']
  rintro _ ⟨u,m,rfl⟩
  exact k u m l

theorem detour (o : IsOpen U) (c : Convex ℝ U) (h : ∀ z ∈ U, Hol f z)
    (a : x ∈ U) (n : f x ≠ 0) (b : y ∈ U) (m : f y ≠ 0) :
    ∃ z : E, ‖z-x‖ ≤ ‖y-x‖ ∧
      segment ℝ x z ⊆ {w ∈ U | f w ≠ 0} ∧ segment ℝ z y ⊆ {w ∈ U | f w ≠ 0} := by
  let L := fun z : ℂ => x + z • (y-x)
  have z0 : L 0 = x := by simp [L]
  have z1 : L 1 = y := by simp [L]
  have p : Continuous L := by unfold L; fun_prop
  have r (t : ℂ) (e : t ∈ L ⁻¹' U) : Hol (f ∘ L) t :=
    (h _ e).comp (ray_hol _ _ _)
  have l : (0:ℂ) ∈ L ⁻¹' U := by rwa [mem_preimage,z0]
  have k : (1:ℂ) ∈ L ⁻¹' U := by rwa [mem_preimage,z1]
  have u := detour_piece (o.preimage p) (complex_convex c x y) r l l (by rwa [Function.comp_apply,z0])
    Complex.zero_im
  have v := detour_piece (o.preimage p) (complex_convex c x y) r l k (by rwa [Function.comp_apply,z1])
    Complex.one_im
  have t : ∃ᶠ z : ℂ in 𝓝 0, z.im ≠ 0 := by
    have w : Tendsto (fun s : ℝ => (s:ℂ)*Complex.I) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Complex.ofReal_zero,zero_mul] using
        ((show Continuous (fun s : ℝ => (s:ℂ)*Complex.I) by fun_prop).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
    exact w.frequently (Eventually.frequently (eventually_mem_nhdsWithin.mono fun s j => by
      simpa using (ne_of_gt j : s ≠ 0)))
  obtain ⟨z,d,g,w,i⟩ := (t.and_eventually (u.and (v.and
    (show ∀ᶠ z in 𝓝 (0:ℂ), ‖z‖ < 1 by simpa [mem_ball] using
      (isOpen_ball.eventually_mem (mem_ball_self (x := (0:ℂ)) one_pos)))))).exists
  have part (s : ℂ) (l : ∀ q ∈ segment ℝ z s, q ∈ L ⁻¹' U ∧ (f ∘ L) q ≠ 0) :
      segment ℝ (L z) (L s) ⊆ {w ∈ U | f w ≠ 0} := by
    rw [segment_eq_image'] at l ⊢
    rintro _ ⟨u,p,rfl⟩
    have e := l _ ⟨u,p,rfl⟩
    dsimp only
    rw [show L z + u • (L s - L z) = L (z + u • (s-z)) by
      simp only [L,add_sub_add_left_eq_sub,← sub_smul,smul_assoc,add_smul,add_assoc]]
    exact e
  refine ⟨L z,?_,?_,?_⟩
  · unfold L
    rw [add_sub_cancel_left,norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) i.le
  · rw [segment_symm]
    simpa only [z0] using part 0 (g d)
  simpa only [z1] using part 1 (w d)

end ComplexAnalysis

end Tilt
end SphereIntegrality
end
