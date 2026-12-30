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
public import LeanK6.SphereIntegrality.NormDeformations.Rotation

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
open scoped RealInnerProductSpace
open Complex
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

theorem common_direction (f : ι → Covec E) (P : E → Prop) (z : P 0)
    (step : ∀ a b, P a → P b → ∀ t : ℝ, P (a + t • b))
    (sep : ∀ i j, i ≠ j → ∃ x, P x ∧ f i x ≠ f j x) :
    ∃ x, P x ∧ Function.Injective (fun i => f i x) := by
  classical
  have a (s : Finset (ι × ι)) : ∃ x, P x ∧ ∀ p ∈ s, p.1 ≠ p.2 → f p.1 x ≠ f p.2 x := by
    induction s using Finset.induction with
    | empty => exact ⟨0,z,by simp⟩
    | @insert p s _ ih =>
      obtain ⟨x,hx,q⟩ := ih
      by_cases e : p.1 ≠ p.2 ∧ f p.1 x = f p.2 x
      · obtain ⟨y,hy,d⟩ := sep _ _ e.1
        have k (r : ι × ι) : ∀ᶠ t : ℝ in 𝓝[>] 0,
            r ∈ s → r.1 ≠ r.2 → f r.1 (x + t • y) ≠ f r.2 (x + t • y) := by
          by_cases c : r ∈ s ∧ r.1 ≠ r.2
          · have l : Tendsto (fun t : ℝ => x + t • y) (𝓝[>] 0) (𝓝 x) := by
              simpa only [zero_smul,add_zero] using
                (show Continuous (fun t : ℝ => x+t • y) by fun_prop).continuousWithinAt
                  (s := Set.Ioi 0) (x := 0) |>.tendsto
            have ht := ((f r.1).continuous.tendsto x).comp l
            have hu := ((f r.2).continuous.tendsto x).comp l
            exact ((ht.sub hu).eventually_ne (sub_ne_zero.mpr (q r c.1 c.2))).mono
              fun _ h _ _ => sub_ne_zero.mp h
          exact .of_forall fun _ u v => (c ⟨u,v⟩).elim
        have p₀ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
        obtain ⟨t,pt,r⟩ := (p₀.and (eventually_all.mpr k)).exists
        refine ⟨_,step _ _ hx hy t,?_⟩
        intro m hm ne
        rcases Finset.mem_insert.mp hm with rfl|h
        · rw [map_add,map_add,map_smul,map_smul,e.2]
          exact fun h => d (mul_left_cancel₀ pt.ne' (add_left_cancel h))
        exact r _ h ne
      refine ⟨x,hx,fun m hm ne => ?_⟩
      rcases Finset.mem_insert.mp hm with rfl|h
      · exact fun h => e ⟨ne,h⟩
      exact q m h ne
  obtain ⟨x,h,k⟩ := a Finset.univ
  exact ⟨x,h,fun i j e => by_contra fun ne => k (i,j) (Finset.mem_univ _) ne e⟩

def phaseDifferential (P : ℝ) (v : ℂ) (r : ℝ) (g : Covec E) : Covec (E × ℂ) :=
  (fderivInnerCLM ℝ (v,phase P r)).comp
    ((ContinuousLinearMap.snd ℝ E ℂ).prod
      ((ContinuousLinearMap.toSpanSingleton ℝ (velocity P r)).comp
        (g.comp (ContinuousLinearMap.fst ℝ E ℂ))))

def tilted (P : ℝ) (v : ℂ) (r : ℝ) (f g : Covec E) : Covec (E × ℂ) :=
  f.comp (ContinuousLinearMap.fst ℝ E ℂ) + phaseDifferential P v r g

theorem tilted_apply (P : ℝ) (v : ℂ) (r : ℝ) (f g : Covec E) (u : E × ℂ) :
    tilted P v r f g u = f u.1 + (⟪v,velocity P r⟫ * g u.1 + ⟪u.2,phase P r⟫) := by
  change f u.1 + fderivInnerCLM ℝ (v,phase P r) (u.2,g u.1 • velocity P r) = _
  rw [fderivInnerCLM_apply,real_inner_smul_right,mul_comm]

theorem skew (v t : ℂ) : ⟪v,I*t⟫ = -⟪I*v,t⟫ := by
  rw [inner_components,inner_components]
  simp

theorem swivel (P r : ℝ) (v : ℂ) :
    ⟪v,velocity P r⟫ = freq P * -⟪I*v,phase P r⟫ := by
  rw [velocity,real_inner_smul_right,skew]

theorem phase_strict (P r : ℝ) : HasStrictDerivAt (phase P) (velocity P r) r := by
  have c : ContDiff ℝ 1 (phase P) := by
    change ContDiff ℝ 1 (fun x : ℝ => Complex.exp (ofRealCLM (freq P * x) * I))
    fun_prop
  exact c.contDiffAt.hasStrictDerivAt (phase_deriv P r) one_ne_zero

theorem phase_strictD {r : E → ℝ} {x : E} {g : Covec E} (P : ℝ) (v : ℂ)
    (h : HasStrictFDerivAt r g x) :
    HasStrictFDerivAt (fun y : E × ℂ => ⟪y.2,phase P (r y.1)⟫)
      (phaseDifferential P v (r x) g) (x,v) := by
  have a := h.comp (x,v) (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := (x,v)))
  have b := (phase_strict P (r x)).hasStrictFDerivAt.comp (x,v) a
  exact (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := (x,v))).inner ℝ b

end Tilt
end SphereIntegrality
end
