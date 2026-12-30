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
public import LeanK6.SphereIntegrality.PeriodicWeights.Bump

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

structure Bumps (D : ClosedHermitianForm Γ X) where
  I : Type
  [fin : Fintype I]
  b : I → Bump D
  plain : ∀ u, Subsingleton (D.chart u).G

attribute [instance] Bumps.fin

open scoped Classical
open Finset
namespace Bumps
variable (A : Bumps D) {p x : X}

abbrev J := Γ × A.I

def cut (j : A.J) : Cut D where
  val x := (A.b j.2).val (j.1 • x)
  grad x := ((A.b j.2).grad (j.1 • x)).comp (Chart.diff D (j.1 • x) j.1 x 0)
  deriv x := by
    have := A.plain
    exact ((A.b j.2).deriv (j.1 • x)).move
  nonneg _ := (A.b j.2).nonneg _
  le _ := (A.b j.2).le _

theorem norm_grad (j : A.J) (x : X) :
    ‖(A.cut j).grad x‖ = ‖(A.b j.2).grad (j.1 • x)‖ := by
  have := A.plain
  exact Chart.pull_iso D x j.1 _

def Covers (L : Set X) : Prop :=
  let _ := D.top
  ∀ p ∈ L, ∃ j : A.J, ∀ᶠ y in 𝓝 p, (A.cut j).val y = 1

theorem cover (D : ClosedHermitianForm Γ X) [∀ u, Subsingleton (D.chart u).G] (L : Set X) (Q : Bump D → Prop)
    (k : ∀ (g : Γ) (x : X), x ∈ L → g • x ∈ L) :
    let _ := D.top
    IsClosed L → (∀ p ∈ L, ∃ b : Bump D, Q b ∧ ∀ᶠ y in 𝓝 p, b.val y = 1) →
    ∃ A : Bumps D, A.Covers L ∧ ∀ i, Q (A.b i) := by
  let _ := D.top
  dsimp only
  intro h a
  obtain ⟨K,c,m⟩ := D.compact
  choose b q r using a
  let U (x : X) := {y | ∃ hx : x ∈ L, ∀ᶠ z in 𝓝 y, (b x hx).val z = 1}
  have n (x) (hx : x ∈ K ∩ L) : U x ∈ 𝓝 x := by
    filter_upwards [(r _ hx.2).eventually_nhds] with y e using ⟨hx.2,e⟩
  obtain ⟨s,u,t⟩ := (c.inter_right h).elim_nhds_subcover U n
  let A : Bumps D := ⟨↥s,fun i => b i (u i i.property).2,fun _ => inferInstance⟩
  refine ⟨A,?_,fun i => q _ _⟩
  intro x hx
  obtain ⟨g,hg⟩ := m x
  obtain ⟨p,hp⟩ := Set.mem_iUnion.mp (t ⟨hg,k g x hx⟩)
  obtain ⟨hs,hu⟩ := Set.mem_iUnion.mp hp
  exact ⟨(g,⟨p,hs⟩),((D.smul_cont g).tendsto x).eventually hu.choose_spec⟩

def onSet (j : A.J) : Set X := {x | j.1 • x ∈ (A.b j.2).carrier}

theorem on_closed (j : A.J) :
    let _ := D.top
    IsClosed (A.onSet j) := by
  let _ := D.top
  let _ := D.t2
  exact (A.b j.2).comp.isClosed.preimage (D.smul_cont j.1)

theorem finite_on (L : Set X) :
    let _ := D.top
    IsCompact L → {j : A.J | ∃ x ∈ L, x ∈ A.onSet j}.Finite := by
  let _ := D.top
  dsimp only
  intro h
  have k := h.union (isCompact_iUnion (fun i => (A.b i).comp))
  refine ((D.proper _ k).prod (Set.finite_univ (α := A.I))).subset ?_
  rintro ⟨g,i⟩ ⟨x,hx,a⟩
  exact ⟨⟨x,Or.inl hx,Or.inr (Set.mem_iUnion.mpr ⟨i,a⟩)⟩,Set.mem_univ _⟩

theorem finite (p : X) : {j : A.J | p ∈ A.onSet j}.Finite := by
  let _ := D.top
  exact (A.finite_on {p} isCompact_singleton).subset fun _ k => ⟨p,rfl,k⟩

def live (x : X) := (A.finite x).toFinset

@[simp] theorem mem_live (j : A.J) : j ∈ A.live x ↔ x ∈ A.onSet j :=
  Set.Finite.mem_toFinset _

theorem live_near (x : X) :
    let _ := D.top
    ∀ᶠ y in 𝓝 x, A.live y ⊆ A.live x := by
  let _ := D.top
  have := A.plain
  obtain ⟨L,k,l⟩ := Bump.compact_nhds D x
  have e (j : A.J) : ∀ᶠ y in 𝓝 x, y ∈ A.onSet j → x ∈ A.onSet j := by
    by_cases a : x ∈ A.onSet j
    · exact .of_forall fun _ _ => a
    filter_upwards [(A.on_closed j).isOpen_compl.mem_nhds a] with y u z using (u z).elim
  have w := A.finite_on L k
  filter_upwards [l,(eventually_all_finite w).mpr (fun j _ => e j)] with y hy a j hj
  rw [mem_live] at hj ⊢
  exact a j ⟨y,hy,hj⟩ hj

theorem off {j : A.J} (e : j ∉ A.live x) : (A.cut j).val x = 0 ∧ (A.cut j).grad x = 0 := by
  have h : j.1 • x ∉ (A.b j.2).carrier := fun k => e ((A.mem_live _).mpr k)
  exact ⟨(A.b j.2).van _ h,norm_eq_zero.mp (by rw [A.norm_grad,(A.b j.2).off_grad h,norm_zero])⟩

def right (g : Γ) : A.J ≃ A.J := (Equiv.mulRight g).prodCongr (Equiv.refl _)

theorem right_val (g : Γ) (x : X) (j : A.J) :
    (A.cut j).val (g • x) = (A.cut (A.right g j)).val x := by
  change (A.b j.2).val (j.1 • g • x) = (A.b j.2).val ((j.1*g) • x)
  rw [mul_smul]

theorem right_mem (g : Γ) (x : X) (j : A.J) :
    j ∈ A.live (g • x) ↔ A.right g j ∈ A.live x := by
  rw [mem_live,mem_live]
  change j.1 • g • x ∈ (A.b j.2).carrier ↔ (j.1 * g) • x ∈ (A.b j.2).carrier
  rw [mul_smul]

theorem overlap : ∃ M : ℕ, ∀ x, (A.live x).card ≤ M := by
  let _ := D.top
  obtain ⟨K,k,l⟩ := D.compact
  refine ⟨(A.finite_on K k).toFinset.card,fun x => ?_⟩
  obtain ⟨g,e⟩ := l x
  have eq : A.live x = (A.live (g • x)).map (A.right g).toEmbedding := by
    ext j
    rw [Finset.mem_map]
    exact ⟨fun h => ⟨(A.right g).symm j,(A.right_mem g x _).mpr (by rwa [Equiv.apply_symm_apply]),(A.right g).apply_symm_apply _⟩,
      fun ⟨i,k,l⟩ => l ▸ (A.right_mem g x i).mp k⟩
  rw [eq,card_map]
  exact card_le_card (Set.Finite.toFinset_mono fun j a => ⟨_,e,a⟩)

end Bumps

end Tilt
end SphereIntegrality
end
