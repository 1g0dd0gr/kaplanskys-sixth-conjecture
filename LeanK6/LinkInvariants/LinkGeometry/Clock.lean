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

public import LeanK6.LinkInvariants.LinkGeometry.AtZero

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Geometry
open LinkApprox LinkLimit SphericalLinks Framing Regularization LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical ContDiff RealInnerProductSpace
variable {m n : ℕ} {s t u r a b d ε : ℝ} {I J : Type*} {l : Filter I} {k : Filter J}
    {C D B : Type} {S : Stereo} {L M : C1Link C E3}

variable {f : C → ℝ → E3} {g : B → ℝ → E3}

def Core (f : C → ℝ → E3) : Prop := RegularFamily (fun _ : Unit => f)

theorem Core.cont (h : Core f) (c : C) : Continuous (f c) :=
  (RegularFamily.point h c).comp ((continuous_const (y:=())).prodMk continuous_id)

theorem Core.per (h : Core f) (c : C) : Periodic (f c) 1 :=
  RegularFamily.periodic h () c

theorem Core.emb (h : Core f) : Embedded f :=
  RegularFamily.embedded h ()

theorem Core.local_order (h : Core f) (c : C) (t : ℝ) :
    ∃ (P : Probe) (a b : ℝ), t ∈ Ioo a b ∧ StrictMonoOn (P ∘ f c) (Ioo a b) := by
  obtain ⟨P,a,b,m,e⟩ := RegularFamily.rising h () c t
  exact ⟨P,a,b,m,e.self_of_nhds⟩

theorem Core.retime [TopologicalSpace I] {φ : I → C → ℝ → ℝ}
    (h : Core f) (u : ∀ c, Continuous fun y : I × ℝ => φ y.1 c y.2)
    (v : ∀ i c, StrictMono (φ i c)) (e : ∀ i c t, φ i c (t+1) = φ i c t + 1) :
    RegularFamily (fun i c => f c ∘ φ i c) := by
  refine ⟨fun c => (h.cont c).comp (u c),
    fun i c => retime_periodic (h.per c) (e i c),
    fun i => retime_embedded h.emb _ (v i) (e i),?_⟩
  intro i c t
  obtain ⟨P,a,b,m,p⟩ := h.local_order c (φ i c t)
  have q := (u c).continuousAt (x:=(i,t)) |>.eventually (isOpen_Ioo.eventually_mem m)
  rw [nhds_prod_eq] at q
  obtain ⟨U,w,V,z,j⟩ := eventually_prod_iff.mp q
  obtain ⟨a',b',l,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp (show {x | V x} ∈ 𝓝 t from z)
  refine ⟨P,a',b',l,?_⟩
  filter_upwards [w] with i a
  exact fun _ b _ d r => p (j a (k b)) (j a (k d)) (v i c r)

theorem Core.relabel (h : Core g) (a : C ≃ B) : Core (fun c => g (a c)) := by
  refine ⟨fun c => RegularFamily.point h (a c), fun _ c => h.per (a c), ?_,
    fun _ c => RegularFamily.rising h () (a c)⟩
  intro _ c d s t e
  obtain ⟨u,v⟩ := h.emb (a c) (a d) s t e
  exact ⟨a.injective u,v⟩

variable [Finite C]

theorem Core.meaning_retime {φ : C → ℝ → ℝ} (h : Core f)
    (u : ∀ c, Continuous (φ c)) (v : ∀ c, StrictMono (φ c)) (e : ∀ c t, φ c (t+1) = φ c t + 1)
    (S : Stereo) (col : C → D) : meaning S f col = meaning S (fun c => f c ∘ φ c) col := by
  have a := h.retime (φ:=fun y c => linearPath id (φ c) y)
    (fun c => continuous_linearPath continuous_id (u c))
    (fun y c => weighted_mono strictMono_id (v c) y) (fun y c => weighted_shift (e c) y)
  simpa only [linearPath_one,linearPath_zero,comp_id] using family_ends a S col

end LeanK6.Divisibility.Geometry
end

