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

public import LeanK6.LinkInvariants.LinkGeometry.Rounded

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

variable [Finite C] {F : I → C → ℝ → E3} {f : C → ℝ → E3}

def meaning (S : Stereo) (f : C → ℝ → E3) (col : C → D) : Set (Class D) :=
  {X | ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ p : Good (averaging f r), X ∈ kind S p.link col}

theorem meaning_eq {K : Set (Class D)} {col : C → D}
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ p : Good (averaging f r), kind S p.link col = K) :
    meaning S f col = K := by
  ext X
  constructor
  · intro a
    change ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ p : Good (averaging f r), X ∈ kind S p.link col at a
    obtain ⟨r,⟨p,b⟩,⟨q,e⟩⟩ := (Eventually.and a h).exists
    exact e ▸ b
  intro b
  filter_upwards [h] with r w
  obtain ⟨p,e⟩ := w
  exact ⟨p,e.symm ▸ b⟩

theorem meaning_congr {g : C → ℝ → E3} {col : C → D}
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ (p : Good (averaging f r)) (q : Good (averaging g r)),
      kind S p.link col = kind S q.link col) :
    meaning S f col = meaning S g col := by
  ext X
  constructor
  · intro a
    filter_upwards [a,h] with r b w
    obtain ⟨p,b⟩ := b
    obtain ⟨_,q,e⟩ := w
    exact ⟨q,e ▸ b⟩
  intro a
  filter_upwards [a,h] with r b w
  obtain ⟨q,b⟩ := b
  obtain ⟨p,_,e⟩ := w
  exact ⟨p,e.symm ▸ b⟩

variable [TopologicalSpace I]

omit [Finite C] in
theorem RegularFamily.vary (h : RegularFamily F)
    (p : ∀ i, Good (averaging (F i) r)) (v : 0 < r) :
    Vary (fun i => (p i).link) := by
  refine ⟨fun c => continuous_avg (F:=fun i => F i c) (h.point c) continuous_const,fun c => ?_⟩
  have u (i : I) := (h.point c).comp ((continuous_const (y:=i)).prodMk continuous_id)
  change Continuous (fun y : I × ℝ => deriv (avg (F y.1 c) r) y.2)
  have d (i : I) (t : ℝ) : deriv (avg (F i c) r) t = r⁻¹ • (F i c (t+r) - F i c t) :=
    (avg_deriv (u i) v.ne' _).deriv
  simp only [d]
  exact (continuous_const (y:=r⁻¹)).smul (((h.point c).comp
    (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub (h.point c))

theorem RegularFamily.eq [CompactSpace I] [PreconnectedSpace I] [LocallyPathConnectedSpace I]
    (h : RegularFamily F) (S : Stereo) (col : C → D) (i j : I) :
    meaning S (F i) col = meaning S (F j) col := by
  apply meaning_congr
  filter_upwards [h.good,self_mem_nhdsWithin] with r p e
  exact ⟨p i,p j,(h.vary p e).kind_eq S col i j⟩

theorem family_ends {F : unitInterval → C → ℝ → E3}
    (h : RegularFamily F) (S : Stereo) (col : C → D) :
    meaning S (F 0) col = meaning S (F 1) col := by
  let : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  exact h.eq S col 0 1

end LeanK6.Divisibility.Geometry
end

