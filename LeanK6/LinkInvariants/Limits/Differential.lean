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

public import LeanK6.LinkInvariants.Limits.Value

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.LinkLimit
open Slabs Refinement LinkApprox Framing Spatial LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical
variable {I J C E : Type*} {l : Filter I} {k : Filter J} {a b c d x t u r s : ℝ}
    {n m : ℕ} [NeZero n] [NeZero m] {D : Type}


variable {F : I → ℝ → E3} {w v z : E3}

theorem positive_derivative {f : ℝ → E3} {P : Probe}
    (h : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t ∧ 0 < P (deriv f t)) :
    StrictMonoOn (P ∘ f) (Ioo a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact P.continuous.comp_continuousOn fun x h₀ => (h x h₀).1.continuousAt.continuousWithinAt
  intro x hx
  obtain ⟨r,u⟩ := h x (interior_subset hx)
  rwa [(P.hasFDerivAt.comp_hasDerivAt x r.hasDerivAt).deriv]

theorem test_near {L : Test} (p : Continuous L) (q : 0 < L w v)
    {W V : I → E3} (h : Tendsto W l (𝓝 w)) (g : Tendsto V l (𝓝 v)) :
    ∀ᶠ i in l, 0 < L (W i) (V i) := by
  have f : Continuous (fun z : E3 × E3 => L z.1 z.2) :=
    (p.comp continuous_fst).clm_apply continuous_snd
  exact ((f.tendsto _).comp (h.prodMk_nhds g)).eventually (Ioi_mem_nhds q)

theorem differentiable_chart (e : LinearIndependent ℝ ![v,w])
    (d : ∀ᶠ y : I × ℝ in l ×ˢ 𝓝 t, DifferentiableAt ℝ (F y.1) y.2)
    (g : Tendsto (fun y : I × ℝ => deriv (F y.1) y.2) (l ×ˢ 𝓝 t) (𝓝 v)) :
    ∃ L, Chart L l F t w := by
  obtain ⟨L,p,q,u,r,_⟩ := choose_test (v:=v) (z:=v) (w:=w) (by intro a _; simpa)
  have m : Tendsto (fun y : (I × E3) × ℝ => (y.1.1,y.2)) ((l ×ˢ 𝓝 w) ×ˢ 𝓝 t) (l ×ˢ 𝓝 t) :=
    (tendsto_fst.comp tendsto_fst).prodMk tendsto_snd
  have h := test_near p r (tendsto_snd.comp tendsto_fst) (g.comp m)
  obtain ⟨A,hA,B,hB,z⟩ := eventually_prod_iff.mp ((m.eventually d).and h)
  obtain ⟨a,b,j,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp (show {x | B x} ∈ 𝓝 t from hB)
  refine ⟨L,a,b,j,?_⟩
  filter_upwards [hA,tendsto_snd.eventually_ne u] with y hy hw
  exact ⟨hw,q _,positive_derivative fun _ ht => z hy (k ht)⟩

theorem continuous_converges [TopologicalSpace I] (h : Continuous (uncurry F)) (i : I) :
    Converges (𝓝 i) F (F i) :=
  fun t => by rw [← nhds_prod_eq]; exact h.tendsto _

variable [TopologicalSpace I] {F G : I → C → ℝ → E3}

theorem Family.of_chart
    (p : ∀ i c, Periodic (F i c) 1) (q : ∀ i c, Periodic (G i c) 1)
    (e : ∀ i, Embedded (F i))
    (f : ∀ c, Continuous (fun y : I × ℝ => F y.1 c y.2))
    (g : ∀ c, Continuous (fun y : I × ℝ => G y.1 c y.2))
    (a : ∀ i c t, ∃ L, Chart L (𝓝 i) (fun i => F i c) t (G i c t)) : Family F G := by
  refine ⟨p,q,e,fun i => ?_⟩
  choose L m using a i
  exact ⟨L,fun c => continuous_converges (F:=fun i => F i c) (f c) i,
    fun c => continuous_converges (F:=fun i => G i c) (g c) i,m⟩

theorem Family.of_deriv
    (p : ∀ i c, Periodic (F i c) 1) (q : ∀ i c, Periodic (G i c) 1)
    (e : ∀ i, Embedded (F i))
    (f : ∀ c, Continuous (fun y : I × ℝ => F y.1 c y.2))
    (g : ∀ c, Continuous (fun y : I × ℝ => G y.1 c y.2))
    (u : ∀ i c, Differentiable ℝ (F i c))
    (v : ∀ c, Continuous (fun y : I × ℝ => deriv (F y.1 c) y.2))
    (r : ∀ i c t, LinearIndependent ℝ ![deriv (F i c) t,G i c t]) : Family F G := by
  refine of_chart p q e f g fun i c t => differentiable_chart (r i c t)
    (Eventually.of_forall fun _ => u _ _ _) ?_
  rw [← nhds_prod_eq]
  exact (v c).tendsto _

end LeanK6.Divisibility.LinkLimit
end

