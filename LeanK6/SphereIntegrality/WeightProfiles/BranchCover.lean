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
public import LeanK6.SphereIntegrality.PeriodicWeights.Partition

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
open Module
variable {K W : Type} [NormedField K] [IsUltrametricDist K]
    [AddCommGroup W] [Module K W] {n : ℕ} {ρ : Γ →* End K W} {N : X → Bld K W n}
open Finset
open scoped Classical
namespace Profile
variable {S : Profile D ρ N} {p x : X}
variable {f g : S.Values ℝ} {d e : S.Values (Covec D.E)}
variable {δ ε P : ℝ}

structure BranchCover (S : Profile D ρ N) (δ : ℝ) where
  base : Bumps D
  cover : base.Covers Set.univ
  func : base.J → S.Values ℝ
  prim : ∀ x j, j ∈ base.live x → S.Primitive δ (func j) x
  move : ∀ (a : Γ) (j : base.J), S.translate a (func j) = func (base.right a j)

theorem cover_of_primitives [FiniteDimensional K W] [CharZero K] (a : S.Primitives δ) :
    Nonempty (S.BranchCover δ) := by
  have := S.plain
  let _ := D.top
  let Q := fun b : Bump D => ∃ f : S.Values ℝ, ∀ x ∈ b.carrier, S.Primitive δ f x
  have t (x : X) (_ : x ∈ (Set.univ : Set X)) : ∃ b : Bump D, Q b ∧ ∀ᶠ y in 𝓝 x, b.val y = 1 := by
    obtain ⟨f,k⟩ := a x
    obtain ⟨b,w,u,_⟩ := Bump.exists_slow D x one_pos (S.Primitive δ f) k.eventually_nhds
    exact ⟨b,⟨f,u⟩,w⟩
  obtain ⟨A,h,b⟩ := Bumps.cover D Set.univ Q (fun _ _ _ => Set.mem_univ _) isClosed_univ t
  choose f k using b
  exact ⟨⟨A,h,fun j => S.translate j.1 (f j.2),
    fun x j e => (k _ _ ((A.mem_live _).mp e)).translate,fun a j => S.translate_mul _ _ _⟩⟩

namespace BranchCover
variable (A : S.BranchCover δ)

def c (j k : A.base.J) : S.Values ℝ := A.func j - A.func k

theorem sub (j k l : A.base.J) (x : X) (i : S.ι x) :
    A.c j l x i - A.c k l x i = A.c j k x i := by
  simp [c,sub_sub_sub_cancel_right]

theorem c_move (a : Γ) (j k : A.base.J) (x : X) (i : S.ι x) :
    A.c j k (a • x) (S.perm a x i) = A.c (A.base.right a j) (A.base.right a k) x i := by
  rw [c,c,← A.move,← A.move]
  rfl

def Conforms (x : X) (C : Finset ℝ) (s : ℝ) : Prop :=
  ∀ j ∈ A.base.live x, ∀ k ∈ A.base.live x, ∀ i, A.c j k x i ∈ C ∧
    ∀ l, S.gap x i l < s → A.c j k x i = A.c j k x l

theorem Conforms.enlarge {A : S.BranchCover δ} {C C' : Finset ℝ} {s s' : ℝ}
    (h : A.Conforms x C s) (c : C ⊆ C') (t : s' ≤ s) : A.Conforms x C' s' := by
  intro j e k a i
  obtain ⟨w,q⟩ := h j e k a i
  exact ⟨c w,fun l p => q _ (p.trans_le t)⟩

theorem conforms_pull {C : Finset ℝ} {s : ℝ} (a : Γ) (h : A.Conforms (a • x) C s) :
    A.Conforms x C s := by
  intro j e k b i
  obtain ⟨j,rfl⟩ := (A.base.right a).surjective j
  obtain ⟨k,rfl⟩ := (A.base.right a).surjective k
  obtain ⟨m,t⟩ := h j ((A.base.right_mem _ _ _).mpr e) k ((A.base.right_mem _ _ _).mpr b)
    (S.perm a x i)
  rw [A.c_move] at m
  refine ⟨m,fun l g => ?_⟩
  simpa only [A.c_move] using t (S.perm a x l) (by rwa [S.gap_perm])

variable [FiniteDimensional K W]

theorem locally (p : X) :
    let _ := D.top
    ∀ᶠ y in 𝓝 p, ∀ j ∈ A.base.live p, ∀ k ∈ A.base.live p, ∀ i,
      A.c j k y i = A.c j k p (S.branch p y i) := by
  let _ := D.top
  exact (eventually_all_finset _).mpr fun j hj =>
    (eventually_all_finset _).mpr fun k hk => (A.prim _ _ hj).diff (A.prim _ _ hk)

theorem near (p : X) :
    let _ := D.top
    ∃ C : Finset ℝ, ∃ s > 0, ∀ᶠ y in 𝓝 p, A.Conforms y C s := by
  let _ := D.top
  let C := (A.base.live p).biUnion fun j =>
    (A.base.live p).biUnion fun k => Finset.univ.image (A.c j k p)
  obtain ⟨s,a,w⟩ := S.separated p
  refine ⟨C,s/4,by positivity,?_⟩
  filter_upwards [A.base.live_near p,A.locally p,w.apart a] with y h c t j hj k hk i
  rw [c _ (h hj) _ (h hk)]
  refine ⟨mem_biUnion.mpr ⟨j,h hj,mem_biUnion.mpr ⟨k,h hk,mem_image_of_mem _ (mem_univ _)⟩⟩,?_⟩
  intro l hl
  have e : S.branch p y i = S.branch p y l := by_contra fun n => hl.not_ge (t _ _ n).le
  rw [c _ (h hj) _ (h hk),e]

theorem finite : ∃ C : Finset ℝ, ∃ s > 0, ∀ x, A.Conforms x C s := by
  let _ := D.top
  obtain ⟨L,k,t⟩ := D.compact
  have u : ∃ C : Finset ℝ, ∃ s > 0, ∀ x ∈ L, A.Conforms x C s := by
    apply k.induction_on (p := fun U => ∃ C : Finset ℝ, ∃ s > 0, ∀ x ∈ U, A.Conforms x C s)
    · exact ⟨∅,1,one_pos,by simp⟩
    · rintro u v h ⟨C,s,a,l⟩
      exact ⟨C,s,a,fun x hx => l x (h hx)⟩
    · rintro u v ⟨C,s,a,l⟩ ⟨B,r,b,m⟩
      exact ⟨C ∪ B,min s r,lt_min a b,fun x hx => hx.elim
        (fun z => (l x z).enlarge Finset.subset_union_left (min_le_left _ _))
        (fun z => (m x z).enlarge Finset.subset_union_right (min_le_right _ _))⟩
    intro x hx
    obtain ⟨C,s,a,h⟩ := A.near x
    exact ⟨_,h.filter_mono nhdsWithin_le_nhds,C,s,a,fun _ hy => hy⟩
  obtain ⟨C,s,a,h⟩ := u
  refine ⟨C,s,a,fun x => ?_⟩
  obtain ⟨g,e⟩ := t x
  exact A.conforms_pull g (h _ e)

end BranchCover
end Profile

end Tilt
end SphereIntegrality
end
