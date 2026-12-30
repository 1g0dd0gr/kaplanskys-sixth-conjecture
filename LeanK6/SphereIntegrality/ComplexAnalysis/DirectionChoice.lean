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
public import LeanK6.SphereIntegrality.ComplexAnalysis.PowerCover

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
variable {x : E} {a b : E → ℂ} {P : E → Prop}


theorem freq_ne {X : Type} [TopologicalSpace X] {p : X} {R : X → Prop} :
    (∃ᶠ y in 𝓝[≠] p, R y) ↔ ∃ᶠ y in 𝓝 p, y ≠ p ∧ R y := by
  change (¬∀ᶠ y in 𝓝[≠] p, ¬ R y) ↔ (¬∀ᶠ y in 𝓝 p, ¬ (y ≠ p ∧ R y))
  simp only [eventually_nhdsWithin_iff,mem_compl_iff,mem_singleton_iff,not_and]

theorem ray_ne {v : E} {z : ℂ} (a : v ≠ 0) (k : z ≠ 0) : x + z • v ≠ x := by
  exact fun h => (smul_ne_zero k a) (add_left_cancel (h.trans (add_zero x).symm))

theorem ray_hol (x v : E) (z : ℂ) : Hol (fun w : ℂ => x+w • v) z :=
  (Hol.const _).add ((Hol.id _).smul (Hol.const _))

theorem ray_tendsto (x v : E) : Tendsto (fun w : ℂ => x+w • v) (𝓝 0) (𝓝 x) := by
  simpa using (ray_hol x v 0).cont.tendsto

theorem direction (k : Hol a x) (m : ∃ᶠ y in 𝓝[≠] x, a y ≠ 0) :
    ∃ v : E, v ≠ 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ), a (x + z • v) ≠ 0 := by
  obtain ⟨R,t,u⟩ := Metric.mem_nhds_iff.mp k.near
  obtain ⟨y,⟨d,e⟩,b⟩ := ((freq_ne.mp m).and_eventually
    (show ∀ᶠ y in 𝓝 x, y ∈ ball x R from ball_mem_nhds x t)).exists
  let v := y-x
  let l := fun z : ℂ => x + z • v
  have j : l 0 = x := by simp [l]
  have q : l 1 = y := by simp [l,v]
  have c : Convex ℝ (l ⁻¹' ball x R) := by
    intro i hi j hj r s hr hs w
    have p := convex_ball x R (show l i ∈ ball x R from hi)
      (show l j ∈ ball x R from hj) hr hs w
    rw [show r • l i + s • l j = l (r • i+s • j) by
      simp only [l,smul_add,add_smul,smul_assoc,add_add_add_comm]
      rw [← add_smul,w,one_smul]] at p
    exact p
  have h (z) (u' : z ∈ l ⁻¹' ball x R) : Hol (a ∘ l) z :=
    (show Hol a (l z) from u u').comp (ray_hol _ _ _)
  have b₀ : 0 ∈ l ⁻¹' ball x R := by rw [mem_preimage,j]; exact mem_ball_self t
  have b₁ : 1 ∈ l ⁻¹' ball x R := by rwa [mem_preimage,q]
  refine ⟨v,sub_ne_zero.mpr d,?_⟩
  rcases (h _ b₀).analytic.eventually_eq_zero_or_eventually_ne_zero with w|w
  · exact (e ((congrArg a q.symm).trans (Hol.ident (f := a ∘ l) c h b₀ b₁ w))).elim
  exact w

variable [FiniteDimensional ℂ E]

theorem chart_exists {v : E} (a : v ≠ 0) :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℂ Y) (_ : FiniteDimensional ℂ Y)
      (e : (Y × ℂ) ≃L[ℂ] E), finrank ℂ Y < finrank ℂ E ∧ ∀ z, e (0,z) = z • v := by
  obtain ⟨l,m⟩ := SeparatingDual.exists_eq_one (R := ℂ) a
  let Y := l.toLinearMap.ker
  have d : Y ≠ ⊤ := by
    intro h
    have t : v ∈ Y := h.symm ▸ Submodule.mem_top
    exact one_ne_zero (m.symm.trans (show l v = 0 from t))
  let e : (↥Y × ℂ) ≃ₗ[ℂ] E := {
    toFun := fun p => p.1.val+p.2 • v
    invFun := fun w => (⟨w-l w • v,by
      change l (w-l w • v) = 0
      rw [map_sub,map_smul,m,smul_eq_mul,mul_one,sub_self]⟩,l w)
    map_add' := by
      intro x y
      simp only [Prod.fst_add,Submodule.coe_add,Prod.snd_add,add_smul]
      abel
    map_smul' := by
      intro t p
      simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,smul_add,
        RingHom.id_apply,smul_assoc]
    left_inv := by
      rintro ⟨y,z⟩
      have q : l y.val = 0 := y.property
      apply Prod.ext
      · apply Subtype.ext
        simp [q,m]
      simp [q,m]
    right_inv := by intro w; exact sub_add_cancel _ _ }
  refine ⟨↥Y,inferInstance,inferInstance,inferInstance,e.toContinuousLinearEquiv,
    Submodule.finrank_lt d,fun z => ?_⟩
  exact zero_add _

end ComplexAnalysis

end Tilt
end SphereIntegrality
end
