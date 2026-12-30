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

public import LeanK6.LinkInvariants.LinkGeometry.Carry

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

variable {F : I → C → ℝ → E3} {f : C → ℝ → E3}

def Rising (l : Filter I) (g : I → ℝ → E3) (t : ℝ) : Prop :=
  ∃ (P : Probe) (a b : ℝ), t ∈ Ioo a b ∧ ∀ᶠ i in l, StrictMonoOn (P ∘ g i) (Ioo a b)

structure Toward (l : Filter I) (F : I → C → ℝ → E3) (f : C → ℝ → E3) : Prop where
  pos : ∀ c, Converges l (fun i => F i c) (f c)
  rising : ∀ c t, Rising l (fun i => F i c) t
  embedded : Embedded f
  periodic : ∀ i c, Periodic (F i c) 1

structure RegularFamily [TopologicalSpace I] (F : I → C → ℝ → E3) : Prop where
  point : ∀ c, Continuous fun p : I × ℝ => F p.1 c p.2
  periodic : ∀ i c, Periodic (F i c) 1
  embedded : ∀ i, Embedded (F i)
  rising : ∀ i c t, Rising (𝓝 i) (fun i => F i c) t

theorem RegularFamily.toward [TopologicalSpace I] (h : RegularFamily F) (i : I) :
    Toward (𝓝 i) F (F i) :=
  ⟨fun c => continuous_converges (h.point c) i, h.rising i,h.embedded i,h.periodic⟩

theorem Toward.separate (h : Toward l F f) (c d : C)
    {U : J → I} {X Y : J → ℝ} (p : Tendsto U k l)
    (q : Tendsto X k (𝓝 s)) (v : Tendsto Y k (𝓝 t)) :
    ∀ᶠ j in k, F (U j) c (X j) = F (U j) d (Y j) → c = d ∧ ∃ b : ℤ, X j = Y j + b := by
  by_cases r : f c s = f d t
  · obtain ⟨rfl,b,rfl⟩ := h.embedded c d s t r
    obtain ⟨P,a,z,m,w⟩ := h.rising c (t+b)
    have u := isOpen_Ioo.eventually_mem m
    filter_upwards [p.eventually w,q.eventually u,(v.add_const (b:ℝ)).eventually u]
      with i g a z e
    exact ⟨rfl,b,g.injOn a z (congrArg P (e.trans (periodic_add_int (h.periodic _ _) _ _).symm))⟩
  have z := ((h.pos c).along p q).prodMk_nhds ((h.pos d).along p v)
  have o : IsOpen {p : E3 × E3 | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
  filter_upwards [z.eventually (o.eventually_mem r)] with i w a
  exact (w a).elim

theorem Toward.eventually_embedded [Finite C] (h : Toward l F f) :
    ∀ᶠ i in l, Embedded (F i) := by
  refine eventually_all.mpr fun c => eventually_all.mpr fun d => ?_
  let P (i : I) (q : ℝ × ℝ) := F i c q.1 = F i d q.2 → c = d ∧ ∃ b : ℤ, q.1 = q.2 + b
  have p : ∀ᶠ i in l, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, P i q := by
    apply compact_uniform (isCompact_Icc.prod isCompact_Icc)
    intro q _
    exact h.separate c d tendsto_fst ((continuous_fst.tendsto q).comp tendsto_snd)
      ((continuous_snd.tendsto q).comp tendsto_snd)
  filter_upwards [p] with i v s t r
  have m (u : ℝ) : Int.fract u ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  obtain ⟨a,b,g⟩ := v (Int.fract s,Int.fract t) ⟨m _,m _⟩
    ((periodic_fract (h.periodic _ _) _).trans (r.trans (periodic_fract (h.periodic _ _) _).symm))
  exact ⟨a,lift_eq_of_fract g⟩

variable {g : I → ℝ → E3} {R : I → ℝ}

theorem Rising.gain (h : Rising l g t) (p : Tendsto R l (𝓝 (0:ℝ)))
    (e : ∀ i, 0 < R i) (b : ∀ i, Continuous (g i)) :
    ∃ (P : Probe) (a z : ℝ), t ∈ Ioo a z ∧ ∀ᶠ i in l, ∀ s ∈ Ioo a z,
      0 < P (deriv (avg (g i) (R i)) s) := by
  obtain ⟨P,a,z,m,v⟩ := h
  obtain ⟨w,o,y⟩ := exists_between m.2
  refine ⟨P,a,w,⟨m.1,o⟩,?_⟩
  filter_upwards [v,p.eventually (Iio_mem_nhds (sub_pos.mpr y))] with i h g s u
  have x := e i
  have r := h (show s ∈ Ioo a z from ⟨u.1,u.2.trans y⟩)
    (show s + R i ∈ Ioo a z from ⟨u.1.trans (lt_add_of_pos_right _ x),by linarith [u.2]⟩)
    (lt_add_of_pos_right _ x)
  rw [(avg_deriv (b i) x.ne' _).deriv,map_smul,map_sub,smul_eq_mul]
  exact mul_pos (inv_pos.mpr x) (sub_pos.mpr r)

end LeanK6.Divisibility.Geometry
end

