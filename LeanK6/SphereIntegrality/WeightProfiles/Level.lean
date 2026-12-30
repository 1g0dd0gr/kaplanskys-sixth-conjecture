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
public import LeanK6.SphereIntegrality.WeightProfiles.Step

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
open scoped ContDiff RealInnerProductSpace
open Metric Set HarmonicMaps LeanK6.PeriodMaps.Harmonic Elliptic
attribute [local instance] InnerProductSpace.complexToReal
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {D : ClosedHermitianForm Γ X}

theorem compact_small {Y : Type} [TopologicalSpace Y] {L : Set Y} (h : IsCompact L)
    (Q : Y → ℝ → Prop) (anti : ∀ y ⦃d b⦄, 0 < d → d ≤ b → Q y b → Q y d)
    (localQ : ∀ p ∈ L, ∃ b > 0, ∀ᶠ y in 𝓝 p, y ∈ L → Q y b) :
    ∃ b > 0, ∀ p ∈ L, Q p b := by
  apply h.induction_on (p := fun A => ∃ b > 0, ∀ p ∈ A, Q p b)
  · exact ⟨1,one_pos,by simp⟩
  · rintro s t e ⟨b,a,k⟩
    exact ⟨b,a,fun p hp => k _ (e hp)⟩
  · rintro s t ⟨b,a,k⟩ ⟨c,e,f⟩
    have q := lt_min a e
    exact ⟨_,q,fun y hy => hy.elim (fun z => anti _ q (min_le_left _ _) (k _ z))
      (fun z => anti _ q (min_le_right _ _) (f _ z))⟩
  intro x hx
  obtain ⟨b,e,f⟩ := localQ x hx
  refine ⟨{y | Q y b},?_,b,e,fun _ hy => hy⟩
  exact eventually_nhdsWithin_iff.mpr f


open Module
variable {K W : Type} [NormedField K] [IsUltrametricDist K]
    [AddCommGroup W] [Module K W] {n : ℕ} {ρ : Γ →* End K W} {N : X → Bld K W n}
open Finset
open scoped Classical
namespace Profile
variable {S : Profile D ρ N} {p x : X}
variable {f g : S.Values ℝ} {d e : S.Values (Covec D.E)}
variable {P : ℝ}
namespace Periodic
variable (T : S.Periodic P) {σ : ℝ} {u : Cut D}
variable {m : ℕ} {δ η τ r : ℝ}

def Level (m : ℕ) : Set X := {x | Fintype.card (S.ι x) ≤ m ∧ ¬ T.Flat x}

def Done (m : ℕ) : Prop := ∀ x, Fintype.card (S.ι x) ≤ m → T.Flat x

theorem level_closed (m : ℕ) :
    let _ := D.top
    IsClosed (T.Level m) := by
  let _ := D.top
  have h : IsClosed {x | Fintype.card (S.ι x) ≤ m} := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro p hp
    exact (S.lower p).mono fun _ h k => hp (h.trans k)
  exact h.inter T.flat_open.isClosed_compl

theorem level_move (m : ℕ) (g : Γ) (x : X) : g • x ∈ T.Level m ↔ x ∈ T.Level m := by
  simp only [Level,Set.mem_ofPred_eq,T.flat_move,Fintype.card_congr (S.perm g x)]

theorem count (k : T.Done m) (p : X) (h : p ∈ T.Level (m+1)) :
    Fintype.card (S.ι p) = m+1 := by
  have a := h.1
  have b : ¬ Fintype.card (S.ι p) ≤ m := fun e => h.2 (k _ e)
  omega

theorem split (k : T.Done m) :
    ∃ σ > 0, ∀ p ∈ T.Level (m+1), S.Separated p (4*σ) := by
  let _ := D.top
  obtain ⟨K,w,l⟩ := D.compact
  obtain ⟨b,e,f⟩ := compact_small (w.inter_right (T.level_closed (m+1)))
    (fun p b => S.Separated p b) (fun p _ _ _ a k i j q => a.trans_lt (k _ _ q))
    (fun p h => by
      obtain ⟨c,a,d⟩ := S.separated p
      refine ⟨c/4,by positivity,?_⟩
      filter_upwards [S.onto p,d.apart a] with y v u hy i j n
      have t := (Fintype.bijective_iff_surjective_and_card (S.branch p y)).mpr
        ⟨v,(T.count k y hy.2).trans (T.count k p h.2).symm⟩
      exact u _ _ (t.1.ne n))
  refine ⟨b/4,by positivity,?_⟩
  rw [show 4*(b/4) = b by ring]
  intro p hp i j n
  obtain ⟨g,r⟩ := l p
  simpa only [S.gap_perm] using f _ ⟨r,(T.level_move _ g p).mpr hp⟩ _ _
    ((S.perm g p).injective.ne n)

variable [FiniteDimensional K W]

def Patch (σ r : ℝ) (x : X) : Prop := T.Zone σ x ∧ Small S σ r x

omit [FiniteDimensional K W] in
theorem patch_pull (a : Γ) (k : T.Patch σ r (a • x)) : T.Patch σ r x :=
  ⟨T.zone_pull a k.1,Small.pull a k.2⟩

theorem patch (s : 0 < σ) (k : S.Separated p (4*σ)) (w : 0 < r) :
    let _ := D.top
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 p, T.Patch σ r y ∧ ∀ i j, S.gap y i j < σ →
      |central P (T.t y i - T.t y j)| ≤ C * ‖Chart.back D p y‖ * S.gap y i j := by
  let _ := D.top
  have cls : ∀ᶠ y in 𝓝 p, ∀ i j, S.gap y i j < σ ↔ S.branch p y i = S.branch p y j := by
    filter_upwards [k.apart (by positivity),S.narrow p s] with y b g i j
    exact ⟨fun h => by_contra fun e => by linarith only [b i j e,h],g i j⟩
  obtain ⟨C,a,d⟩ := (T.here p).2.thin
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [T.rep p,d,(T.here p).2.cont (show 0 < P/8 by linarith [T.pos]),
    cls,cls.eventually_nhds,S.compose p,S.narrow p w] with y h b e g l o u
  have close (i j : S.ι y) (c : S.gap y i j < σ) : |T.lift p y i - T.lift p y j| < P/4 := by
    have z := e i
    rw [(g _ _).mp c] at z
    exact (abs_sub_le _ _ _).trans_lt ((add_lt_add z (by rw [abs_sub_comm]; exact e j)).trans_eq
      (show P/8+P/8=P/4 by ring))
  refine ⟨⟨⟨?_,⟨_,h.1,close⟩,?_⟩,fun i j c => (u i j ((g _ _).mp c)).le⟩,?_⟩
  · intro i j c
    ext t
    simp only [mem_pool,g,(g i j).mp c]
  · filter_upwards [l,o] with z v m i j
    rw [v,g,m]
    rfl
  intro i j c
  rw [central_eq ((h.1 i).sub (h.1 j)) ((close _ _ c).trans (by linarith [T.pos]))]
  apply (b _ _ ((g _ _).mp c)).trans
  have nn : 0 ≤ S.gap y i j := norm_nonneg _
  gcongr
  linarith

end Periodic
end Profile

end Tilt
end SphereIntegrality
end
