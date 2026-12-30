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
public import LeanK6.SphereIntegrality.ComplexAnalysis.Monodromy
public import Mathlib.Analysis.Complex.RemovableSingularity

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
open Metric Set Module Complex
open scoped Classical Real
namespace ComplexAnalysis
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {r : ℝ}
    {ι : Type} {S : ℂ → Finset V} {g : ι → ℂ → V}


def ann (e : ℕ) (r : ℝ) := {z : ℂ | z ≠ 0 ∧ ‖z^e‖ < r}

variable {e : ℕ} {z : ℂ}

theorem ann.isOpen (e : ℕ) (r : ℝ) : IsOpen (ann e r) :=
  isOpen_ne.inter (isOpen_lt (continuous_id.pow e).norm continuous_const)

theorem ann.near (a : 0 < e) (b : 0 < r) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ ann e r := by
  have c : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z^e‖ < r :=
    (isOpen_lt (continuous_id.pow e).norm continuous_const).eventually_mem
      (by simp [zero_pow a.ne',b])
  exact (eventually_mem_nhdsWithin.and (c.filter_mono nhdsWithin_le_nhds)).mono fun _ h => h

theorem ann.to_preDisc (m : z ∈ ann e r) : (e:ℂ) * log z ∈ preDisc r := by
  change ‖exp ((e:ℂ) * log z)‖ < r
  rw [exp_natCast_mul,exp_log m.1]
  exact m.2

theorem log_hol {f : ℂ → V} (h : ∀ z ∈ preDisc r, f (z+(e:ℂ)*turn) = f z)
    (m : z ∈ ann e r) (c : Hol f ((e:ℂ)*log z)) :
    Hol (fun w => f ((e:ℂ)*log w)) z := by
  let u := fun w => log z + log (w/z)
  have t : u z = log z := by simp [u,div_self m.1]
  have a : Hol log (z/z) := by
    rw [div_self m.1]
    exact (isOpen_slitPlane.eventually_mem one_mem_slitPlane).mono (fun _ d => differentiableAt_log d)
  have v : Hol u z := (Hol.const _).add (a.comp (f := fun w => w/z) ((Hol.id _).div (Hol.const _) m.1))
  apply (c.comp_of_eq ((Hol.const _).mul v) (congrArg (fun w => (e:ℂ)*w) t)).congr
  filter_upwards [(ann.isOpen e r).eventually_mem m] with w d
  apply periodic_on h (ann.to_preDisc d)
  rw [show u w = log z + log (w/z) from rfl,exp_add,exp_log m.1,exp_log (div_ne_zero d.1 m.1),
    exp_log d.1,mul_div_cancel₀ _ m.1]

theorem unwind (a : 0 < r) (h : ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → Branches S z) :
    ∃ e : ℕ, 0 < e ∧ ∃ (ι : Type) (_ : Fintype ι) (v : ι → ℂ → V),
      Labelling (fun z => S (z^e)) (ann e r) ι v ∧ ∀ i, ∀ z ∈ ann e r, Hol (v i) z := by
  have k : ∀ z ∈ preDisc r, Branches (S ∘ exp) z :=
    fun z t => (h _ (exp_ne_zero z) t).comp (.of_forall fun _ => differentiable_exp _)
  obtain ⟨w,u⟩ := preDisc.nonempty a
  obtain ⟨f,l,_,b⟩ := Branches.label_on k (preDisc.openSet r) (preDisc.convex a) u
  obtain ⟨n,p,d⟩ := turns a k l
  let v := fun (i : ↥(S (exp w))) z => f i ((n:ℂ)*log z)
  have j (i) (z : ℂ) (m : z ∈ ann n r) : Hol (v i) z := log_hol (d i) m (b i _ (ann.to_preDisc m))
  refine ⟨n,p,_,inferInstance,v,⟨fun i y m => (j i y m).cont.continuousWithinAt,
    fun _ t => l.inj _ (ann.to_preDisc t),?_⟩,j⟩
  intro z t x
  have L := l.mem _ (ann.to_preDisc t) x
  rw [Function.comp_apply,exp_natCast_mul,exp_log t.1] at L
  exact L

theorem remove [CompleteSpace V] {f : ℂ → V} (k : ∀ᶠ w in 𝓝[≠] z, Hol f w)
    (a : ∃ M, ∀ᶠ w in 𝓝[≠] z, ‖f w‖ ≤ M) :
    ∃ g : ℂ → V, Hol g z ∧ g =ᶠ[𝓝[≠] z] f := by
  obtain ⟨M,b⟩ := a
  have t := tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under
    (k.mono fun _ d => d.diff) (show IsBoundedUnder (· ≤ ·) (𝓝[≠] z) (fun w => ‖f w-f z‖) from
      ⟨M+‖f z‖,b.mono fun w p => (norm_sub_le _ _).trans (by gcongr)⟩)
  let g := Function.update f z (limUnder (𝓝[≠] z) f)
  have e : g =ᶠ[𝓝[≠] z] f :=
    eventually_mem_nhdsWithin.mono fun _ m => Function.update_of_ne m _ _
  refine ⟨g,Hol.of_analytic (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
    (continuousAt_update_same.mpr t)),e⟩
  filter_upwards [k,eventually_mem_nhdsWithin] with w q v
  exact q.diff.congr_of_eventuallyEq ((eventually_ne_nhds v).mono fun _ m => Function.update_of_ne m _ _)

end ComplexAnalysis

end Tilt
end SphereIntegrality
end
