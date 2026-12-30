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
public import LeanK6.SphereIntegrality.LocalDecompositions.Projections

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
open Set HarmonicMaps Metric
variable {K W ι : Type} [NormedField K] [IsUltrametricDist K]
    [AddCommGroup W] [Module K W] [Fintype ι] {n : ℕ}
    {D Q : Pieces K W ι} {N M : Bld K W n}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Bld K W n} {α : ι → Covec E} {x : E} {U : Set E} {ε : ℝ}

namespace Pieces
variable {κ μ : Type} [Fintype κ] [Fintype μ] {B : Pieces K W κ} {C : Pieces K W μ}
    {β : κ → Covec E} {f : κ → ι} {g : μ → κ}

def Refines (B : Pieces K W κ) (D : Pieces K W ι) (N : Bld K W n) (f : κ → ι) : Prop :=
  ∀ k i, f k ≠ i → ∀ a, a ∈ B.space k → a ≠ 0 → N.val (D.atIndex i a) < N.val a

theorem Refines.id (D : Pieces K W ι) (N : Bld K W n) : D.Refines D N _root_.id := by
  intro k i ne a m p
  rw [D.off (Ne.symm ne) m,mag_zero]
  exact mag_pos _ p

omit [IsUltrametricDist K] in
theorem Refines.hit (h : B.Refines D N f) {k : κ} {i : ι} {a : W}
    (m : a ∈ B.space k) (ne : a ≠ 0) (p : N.val (D.atIndex i a) = N.val a) : f k = i :=
  by_contra fun q => (h _ _ q a m ne).ne p

theorem Refines.unique {l : κ → ι} (h : B.Refines D N f) (hl : B.Refines D N l)
    (b : B.Full) (d : D.Ortho N) : f = l := by
  funext k
  obtain ⟨a,m,ne⟩ := b k
  obtain ⟨i,r⟩ := d.peak ne
  exact (h.hit m ne r).trans (hl.hit m ne r).symm

theorem Refines.surjective (h : B.Refines D N f) (b : B.Ortho N) (d : D.Full) :
    Function.Surjective f := by
  intro i
  obtain ⟨a,m,ne⟩ := d i
  by_contra! e
  have q : N.val (D.atIndex i (∑ k, B.atIndex k a)) < N.val a := by
    rw [map_sum]
    apply mag_sum_lt N (mag_pos N ne)
    intro k _
    by_cases z : B.atIndex k a = 0
    · rw [z,map_zero,mag_zero]; exact mag_pos _ ne
    exact (h k i (e k) _ (B.mem _ _) z).trans_le (b k a)
  rw [B.total,D.fixed m] at q
  exact q.false

theorem Refines.trans (e : C.Refines B N g) (h : B.Refines D N f)
    (b : B.Ortho N) (d : D.Ortho N) : C.Refines D N (f ∘ g) := by
  intro k i ne a m p
  conv_lhs => rw [← B.total a,map_sum]
  apply mag_sum_lt N (mag_pos N p)
  intro l _
  by_cases t : g k = l
  · subst l
    by_cases z : B.atIndex (g k) a = 0
    · rw [z,map_zero,mag_zero]; exact mag_pos _ p
    exact (h (g k) i ne _ (B.mem _ _) z).trans_le (b _ a)
  exact (d _ _).trans_lt (e k l t a m p)

theorem Refines.matches [DecidableEq ι] (h : B.Refines D N f) (b : B.Ortho N) (d : D.Ortho N) :
    (B.group f).Matches D N :=
  d.matches_group b f fun _ _ _ m ne p => h.hit m ne p

omit [IsUltrametricDist K] in
theorem refines_of_matches [DecidableEq ι] (h : (B.group f).Matches D N) :
    B.Refines D N f := by
  intro k i ne a m p
  have z := h _ _ ne a p
  rwa [(B.group f).fixed (B.group_mem f m)] at z

theorem Refines.near {Y : Type} {G : Y → Bld K W n} {l : Filter Y} (h : B.Refines D N f)
    (b : B.Ortho N) (d : D.Ortho N) (u : NearNorm G l N) :
    ∀ᶠ y in l, B.Refines D (G y) f := by
  classical
  exact ((h.matches b d).near u).mono fun _ => refines_of_matches

theorem Refines.push (h : B.Refines D N f) (L : W ≃ₗ[K] W) :
    (B.move L).Refines (D.move L) (Bld.act L N) f := by
  intro k i ne a m p
  obtain ⟨v,rfl⟩ := L.surjective a
  rw [move_apply,push_val,push_val]
  exact h k i ne v ((B.move_mem L _ _).mp m)
    (by intro r; rw [r,map_zero] at p; contradiction)

omit [IsUltrametricDist K] in
theorem Full.move (h : D.Full) (L : W ≃ₗ[K] W) : (D.move L).Full := by
  intro i
  obtain ⟨u,m,p⟩ := h i
  exact ⟨L u,(D.move_mem _ _ _).mpr m,(map_ne_zero_iff _ L.injective).mpr p⟩

theorem Strict.refines (h : D.Strict F x α) (s : B.Strict F x β)
    (a : ∀ i k, α i = β k → f k = i) : B.Refines D (F x) f := by
  intro k i ne v m p
  exact (h.ortho.self_of_nhds i v).lt_of_ne fun q => ne (a _ _ (h.active s m p q))

theorem Strict.refinement (h : D.Strict F x α) (inj : Function.Injective α)
    (s : B.Strict F x β) (m : B.Full) :
    ∃ f : κ → ι, (∀ k, α (f k) = β k) ∧ B.Refines D (F x) f := by
  choose f e using h.hit s m
  exact ⟨f,e,h.refines s (fun i k u => inj ((e k).trans u.symm))⟩

theorem Strict.near_refinement (h : D.Strict F x α) (inj : Function.Injective α)
    (p : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ (κ : Type) [Fintype κ] (B : Pieces K W κ) (β : κ → Covec E),
      B.Strict F y β → B.Full →
      ∃ f : κ → ι, B.Refines D (F y) f ∧ ∀ k, ‖α (f k)-β k‖ < ε := by
  classical
  have g (i j : ι) : ∀ᶠ t in 𝓝 (0:ℝ), ‖α i - α j‖ ≤ t+t → i = j := by
    by_cases eq : i = j
    · exact .of_forall fun _ _ => eq
    have e := norm_pos_iff.mpr (sub_ne_zero.mpr (inj.ne eq))
    have b := (continuous_id.add continuous_id).tendsto (0:ℝ)
    exact (b.eventually (gt_mem_nhds (by simpa using e : id (0:ℝ)+id 0 < ‖α i-α j‖))).mono
      fun _ l r => (l.not_ge r).elim
  have t : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨δ,δ₀,δε,gap⟩ := (t.and (((gt_mem_nhds p : ∀ᶠ d in 𝓝 (0:ℝ), d < ε).and
    (eventually_all.mpr fun i => eventually_all.mpr (g i))).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨U,u,hU⟩ := h _ δ₀
  filter_upwards [eventually_eventually_nhds.mpr u] with y hy τ ft A a s m
  obtain ⟨f,k,b⟩ := hU.assign δ₀.le gap hy s m
  exact ⟨f,refines_of_matches b,fun j => (k j).trans_lt δε⟩

end Pieces

end Tilt
end SphereIntegrality
end
