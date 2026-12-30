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

public import LeanK6.LinkInvariants.LinkGeometry.Directed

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

def averaging (f : C → ℝ → E3) (r : ℝ) : C → ℝ → E3 := fun c => avg (f c) r

variable {R : I → ℝ}

theorem Toward.average (h : Toward l F f) (p : Tendsto R l (𝓝 (0:ℝ)))
    (e : ∀ i, 0 < R i) (b : ∀ i c, Continuous (F i c)) :
    Toward l (fun i => averaging (F i) (R i)) f := by
  refine ⟨fun c => converges_avg (h.pos c) (fun i => b i c) p,?_,h.embedded,
    fun i c => periodic_avg (h.periodic i c) _⟩
  intro c t
  obtain ⟨P,a,z,m,v⟩ := (h.rising c t).gain p e (fun i => b i c)
  refine ⟨P,a,z,m,?_⟩
  filter_upwards [v] with i g
  exact positive_derivative fun s hs =>
    ⟨(avg_deriv (b i c) (e i).ne' _).differentiableAt,g s hs⟩

structure Good (f : C → ℝ → E3) : Prop where
  periodic : ∀ c, Periodic (f c) 1
  smooth : ∀ c, ContDiff ℝ 1 (f c)
  immersed : ∀ c t, deriv (f c) t ≠ 0
  embedded : Embedded f

def Good.link (p : Good f) : C1Link C E3 := ⟨f,p.periodic,p.smooth,p.immersed,p.embedded⟩

variable [Finite C]

theorem Toward.good (h : Toward l F f) (p : Tendsto R l (𝓝 (0:ℝ)))
    (e : ∀ i, 0 < R i) (b : ∀ i c, Continuous (F i c)) :
    ∀ᶠ i in l, Good (averaging (F i) (R i)) := by
  have u : ∀ᶠ i in l, ∀ c, ∀ t ∈ Icc (0:ℝ) 1, deriv (avg (F i c) (R i)) t ≠ 0 := by
    refine eventually_all.mpr fun c => ?_
    apply compact_uniform isCompact_Icc
    intro t _
    obtain ⟨P,a,z,m,v⟩ := (h.rising c t).gain p e (fun i => b i c)
    filter_upwards [tendsto_fst.eventually v,tendsto_snd.eventually (isOpen_Ioo.eventually_mem m)]
      with q g w
    exact fun y => (g _ w).ne' (by rw [y,map_zero])
  filter_upwards [(h.average p e b).eventually_embedded,u] with i g a
  refine ⟨fun c => periodic_avg (h.periodic _ _) _,fun c => avg_smooth (b i c) (e i).ne',
    fun c t => ?_,g⟩
  have m := a c (Int.fract t) ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  rwa [periodic_fract (periodic_derivative (periodic_avg (h.periodic i c) _))] at m

variable [TopologicalSpace I] [CompactSpace I]

theorem RegularFamily.good (h : RegularFamily F) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i, Good (averaging (F i) r) := by
  let l := 𝓝[>] (0:ℝ)
  have u : ∀ᶠ r in l, ∀ i ∈ (univ : Set I), Good (averaging (F i) r) := by
    apply compact_uniform isCompact_univ
    intro i _
    let P (v : ℝ × I) := Good (averaging (F v.2) v.1)
    let w := {v : ℝ × I // 0 < v.1}
    let V : w → ℝ × I := Subtype.val
    let k := comap V (l ×ˢ 𝓝 i)
    have p : Tendsto V k (l ×ˢ 𝓝 i) := tendsto_comap
    have e : Toward k (fun v => F (V v).2) (F i) :=
      ⟨fun c => ((h.toward i).pos c).pull (tendsto_snd.comp p),
        fun c t => by
          obtain ⟨P,a,b,m,v⟩ := h.rising i c t
          exact ⟨P,a,b,m,(tendsto_snd.comp p).eventually v⟩,
        h.embedded i,fun v => h.periodic (V v).2⟩
    have b : ∀ᶠ v in k, P (V v) := e.good (R:=fun v => (V v).1)
      ((tendsto_fst.comp p).mono_right nhdsWithin_le_nhds)
      (fun v => v.property) (fun v c => (h.point c).comp (continuous_const.prodMk continuous_id))
    rw [eventually_comap] at b
    filter_upwards [b,tendsto_fst.eventually (self_mem_nhdsWithin (s:=Ioi (0:ℝ)))] with v z m
    exact z ⟨v,m⟩ rfl
  exact u.mono fun _ a i => a i trivial

end LeanK6.Divisibility.Geometry
end

