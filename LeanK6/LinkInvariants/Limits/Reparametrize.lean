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

public import LeanK6.LinkInvariants.Limits.Relabel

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


variable {F G : I → C → ℝ → E3} {f g : C → ℝ → E3}
    {S : I → ℝ → ℝ} {L : Test} {H : I → ℝ → E3} {w : E3}

theorem Chart.comp (h : Chart L l H s w) (m : ∀ i, StrictMono (S i))
    (q : Tendsto (uncurry S) (l ×ˢ 𝓝 t) (𝓝 s)) :
    Chart L l (fun i => H i ∘ S i) t w := by
  obtain ⟨a,b,k,u⟩ := h
  obtain ⟨U,hU,V,hV,M⟩ := eventually_prod_iff.mp (q.eventually (isOpen_Ioo.eventually_mem k))
  obtain ⟨c,d,g,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp (show {x | V x} ∈ 𝓝 t from hV)
  refine ⟨c,d,g,?_⟩
  filter_upwards [u,tendsto_fst.eventually hU] with y e r
  exact ⟨e.1,e.2.1,fun _ i _ j l => e.2.2 (M r (h i)) (M r (h j)) (m _ l)⟩

theorem commutes_int {f : ℝ → ℝ} (e : ∀ t, f (t+1) = f t + 1) (t : ℝ) (k : ℤ) :
    f (t+k) = f t + k := by
  have h : Periodic (fun x => f x - x) 1 := by intro t; simp only [e]; ring
  have a := periodic_add_int h t k
  linarith only [a]

theorem retime_embedded (a : Embedded f) (φ : C → ℝ → ℝ) (m : ∀ c, StrictMono (φ c))
    (q : ∀ c t, φ c (t+1) = φ c t + 1) : Embedded (fun c => f c ∘ φ c) := by
  intro i j s t e
  obtain ⟨rfl,k,h⟩ := a i j (φ i s) (φ j t) e
  exact ⟨rfl,k,(m _).injective (h.trans (commutes_int (q _) _ _).symm)⟩

theorem retime_periodic {f : ℝ → E3} (p : Periodic f 1) {φ : ℝ → ℝ}
    (q : ∀ t, φ (t+1) = φ t + 1) : Periodic (f ∘ φ) 1 := by
  intro t
  rw [comp_apply,q,p,comp_apply]

def Stable (f g : C → ℝ → E3) := Family (fun _ : Unit => f) (fun _ : Unit => g)

theorem of_smooth {L : C1Link C E3} (V : LinkApprox.Framing L) : Stable L.curve V.vector :=
  Family.of_deriv (fun _ => L.periodic) (fun _ => V.periodic) (fun _ => L.embedded)
    (fun c => (L.smooth c).continuous.comp continuous_snd)
    (fun c => (V.smooth c).continuous.comp continuous_snd)
    (fun _ c => (L.smooth c).differentiable one_ne_zero)
    (fun c => (L.smooth c).continuous_deriv_one.comp continuous_snd) (fun _ => V.transverse)

theorem Stable.retime [TopologicalSpace I] {φ : I → C → ℝ → ℝ}
    (h : Stable f g) (v : ∀ c, Continuous (fun p : I × ℝ => φ p.1 c p.2))
    (m : ∀ i c, StrictMono (φ i c)) (q : ∀ i c t, φ i c (t+1) = φ i c t + 1) :
    Family (fun i c => f c ∘ φ i c) (fun i c => g c ∘ φ i c) := by
  obtain ⟨L,a⟩ := h.near ()
  refine ⟨fun i c => retime_periodic (h.core () c) (q i c),
    fun i c => retime_periodic (h.vector () c) (q i c),
    fun i => retime_embedded (h.embeds ()) _ (m i) (q i),fun i => ?_⟩
  have p (c : C) (t : ℝ) : Tendsto (fun y : I × ℝ => φ y.1 c y.2)
      (𝓝 i ×ˢ 𝓝 t) (𝓝 (φ i c t)) := by rw [← nhds_prod_eq]; exact (v c).tendsto _
  refine ⟨fun c t => L c (φ i c t),fun c t => ?_,fun c t => ?_,fun c t => ?_⟩
  · exact (a.pos c).along tendsto_const_nhds (p c t)
  · exact (a.field c).along tendsto_const_nhds (p c t)
  exact ((a.chart c _).pull tendsto_const_nhds).comp (S:=fun i => φ i c) (fun i => m i c) (p c t)


theorem weighted_mono {f g : ℝ → ℝ} (a : StrictMono f) (b : StrictMono g) (u : unitInterval) :
    StrictMono (linearPath f g u) := by
  intro x y h
  by_cases e : u.val = 0
  · simpa [linearPath,blend,e] using a h
  have q := lt_of_le_of_ne u.property.1 (Ne.symm e)
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (a h).le (sub_nonneg.mpr u.property.2))
    (mul_lt_mul_of_pos_left (b h) q)

theorem weighted_shift {f : ℝ → ℝ} (q : ∀ t, f (t+1) = f t + 1)
    (u : unitInterval) (t : ℝ) : linearPath id f u (t+1) = linearPath id f u t + 1 := by
  simp only [linearPath,blend,q,smul_eq_mul,id_eq]
  ring

variable [Finite C] {col : C → D} {d : FramedLink D}

theorem Stable.calculates (h : Stable f g) (col : C → D) :
    ∃ d, Calculates f g col d := Family.calculates h () col

theorem Stable.retime_iff {φ : C → ℝ → ℝ} (h : Stable f g) (u : ∀ c, Continuous (φ c))
    (m : ∀ c, StrictMono (φ c)) (q : ∀ c t, φ c (t+1) = φ c t + 1) :
    Calculates (fun c => f c ∘ φ c) (fun c => g c ∘ φ c) col d ↔ Calculates f g col d := by
  have a := h.retime (φ:=fun y c => linearPath id (φ c) y)
    (fun c => continuous_linearPath continuous_id (u c))
    (fun y c => weighted_mono strictMono_id (m c) y) (fun y c => weighted_shift (q c) y)
  simpa only [linearPath_one,linearPath_zero,comp_id] using a.equivalent 1 0 col d

end LeanK6.Divisibility.LinkLimit
end

