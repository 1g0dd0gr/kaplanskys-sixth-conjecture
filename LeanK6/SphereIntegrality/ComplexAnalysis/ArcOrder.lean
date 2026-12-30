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

theorem leading [CompleteSpace E] {f : ℂ → E} (h : Hol f 0) (a : f 0 = 0)
    (b : ∀ᶠ s in 𝓝[≠] (0:ℂ), f s ≠ 0) :
    ∃ (n : ℕ) (u v : ℂ → E), ContinuousAt u 0 ∧ ContinuousAt v 0 ∧ u 0 ≠ 0 ∧ v 0 ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0:ℂ), f s = s^n • u s ∧ s • deriv f s = s^n • v s := by
  obtain ⟨n,u,k,t,m⟩ := h.analytic.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr
    (fun e => (b.and (e.filter_mono nhdsWithin_le_nhds)).exists.elim fun _ v => v.1 v.2)
  have e : f =ᶠ[𝓝 0] ((fun z : ℂ => z)^n • u) := m.mono fun z q => by
    rw [q,sub_zero]
    rfl
  have l : n ≠ 0 := by
    intro r
    apply t
    simpa only [r,pow_zero,one_smul,a] using m.self_of_nhds.symm
  let v := fun z : ℂ => z • deriv u z + (n:ℂ) • u z
  refine ⟨n,u,v,k.continuousAt,(continuousAt_id.smul k.deriv.continuousAt).add
    (continuousAt_const.smul k.continuousAt),t,?_,?_⟩
  · simpa only [v,zero_smul,zero_add] using smul_ne_zero (Nat.cast_ne_zero (R := ℂ) |>.mpr l) t
  filter_upwards [e,e.deriv,k.eventually_analyticAt] with z r q p
  refine ⟨r,?_⟩
  rw [q,(((hasDerivAt_id' z).pow n).smul p.differentiableAt.hasDerivAt).deriv]
  simp only [Pi.pow_apply,v,smul_add,mul_one,smul_smul]
  rw [mul_comm z (z^n),← mul_assoc,mul_comm z (n:ℂ),mul_assoc,← pow_succ',
    Nat.sub_add_cancel (Nat.pos_of_ne_zero l),mul_comm (n:ℂ)]

theorem no_small_tensor [CompleteSpace E] {y : ℂ → E} {r : ℂ → ℂ} {T : ℂ → E →L[ℂ] E}
    (h : Hol y 0) (a : y 0 = 0) (k : Hol r 0) (b : r 0 = 0)
    (c : ContinuousAt T 0) (d : T 0 = 0)
    (u : ∀ᶠ s in 𝓝[≠] (0:ℂ), y s ≠ 0 ∧ r s ≠ 0 ∧
      r s • (T s (deriv y s)) = deriv r s • y s) : False := by
  obtain ⟨m,p,q,j,l,e,_,v⟩ := leading h a (u.mono fun _ t => t.1)
  obtain ⟨n,P,Q,o,i,_,f,w⟩ := leading k b (u.mono fun _ t => t.2.1)
  have eq : ∀ᶠ s in 𝓝[≠] (0:ℂ), P s • T s (q s) = Q s • p s := by
    filter_upwards [u,mem_nhdsWithin_of_mem_nhds v,mem_nhdsWithin_of_mem_nhds w,
      self_mem_nhdsWithin] with s r' g h' s0
    have k : r s • T s (s • deriv y s) = (s • deriv r s) • y s := by
      rw [map_smul,smul_comm (r s),r'.2.2,smul_assoc]
    rw [g.2,g.1,h'.1,h'.2,map_smul,smul_assoc,smul_assoc,
      smul_comm (P s) (s^m),smul_comm (Q s) (s^m)] at k
    exact smul_right_injective _ (pow_ne_zero m s0)
      (smul_right_injective _ (pow_ne_zero n s0) k)
  have m := tendsto_nhds_unique_of_eventuallyEq
    ((o.smul (c.clm_apply l)).tendsto.mono_left nhdsWithin_le_nhds)
    ((i.smul j).tendsto.mono_left nhdsWithin_le_nhds) eq
  exact smul_ne_zero f e (by simpa [d] using m.symm)

end ComplexAnalysis

end Tilt
end SphereIntegrality
end
