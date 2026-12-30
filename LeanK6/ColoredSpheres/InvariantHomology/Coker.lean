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

public import LeanK6.ColoredSpheres.InvariantHomology.Stalk

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology
open Module LinearMap
open LeanK6.ColoredSpheres
universe u v w

section Cokernel
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [IsNoetherianRing R] [IsJacobsonRing R]

/-- The support of the finite cokernel is contained in V(a), so a single
power of the full ideal annihilates the whole cokernel. -/
theorem coker_power (a : Ideal R) (f : M →ₗ[R] N)
    [Module.Finite R (N ⧸ range f)] (hf : SurjAway a f) :
    ∃ h : ℕ, 0 < h ∧ ∀ r ∈ a ^ h, ∀ z : N ⧸ range f, r • z = 0 := by
  obtain ⟨n,y,hy⟩ := Module.Finite.exists_fin (R:=R) (M:=N ⧸ range f)
  choose x hx using fun i => (range f).mkQ_surjective (y i)
  obtain ⟨h,pos,hh⟩ := powerForFamily a f hf x
  refine ⟨h,pos,fun r hr z => ?_⟩
  have hz : z ∈ Submodule.span R (Set.range y) := by rw [hy]; exact Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    rw [← hx,← map_smul,Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hh i r hr)
  | zero => exact smul_zero _
  | add u v _ _ hu hv => rw [smul_add,hu,hv,add_zero]
  | smul c v _ hv => rw [smul_comm r,hv,smul_zero]
end Cokernel

section Graded
variable {k : Type u} {R : Type v} {U : Type w} [Field k] [CommRing R]
  [Algebra k R] [AddCommGroup U] [Module k U] [Module R U] [IsScalarTower k R U]
  [Module.Finite R U]
  {n : ℕ} (G : (Fin n → ℕ) → Submodule k U)

/-- A finite module with a homogeneous decomposition has finitely many
homogeneous generators, without a choice of a free presentation. -/
theorem graded_generators (hs : (⨆ α, G α) = ⊤) :
    ∃ (γ : Type w) (_ : Fintype γ) (y : γ → U) (shift : γ → Fin n → ℕ),
      Submodule.span R (Set.range y) = ⊤ ∧ ∀ j, y j ∈ G (shift j) := by
  classical
  let A := Σ α, G α
  let F (i : A) := Submodule.span R {(i.2 : U)}
  have hall : ⊤ ≤ ⨆ i, F i := by
    have h : (⊤ : Submodule k U) ≤ (⨆ i, F i).restrictScalars k := by
      rw [← hs]
      refine iSup_le fun α z hz => ?_
      exact Submodule.mem_iSup_of_mem (⟨α,⟨z,hz⟩⟩ : A)
        (Submodule.subset_span (Set.mem_singleton _))
    exact fun z _ => h (Submodule.mem_top)
  have hK := (Submodule.fg_iff_compact _).mp (Module.Finite.fg_top (R:=R) (M:=U))
  obtain ⟨s,hs⟩ := hK.exists_finset_of_le_iSup F hall
  refine ⟨s,inferInstance,fun i => i.val.2,fun i => i.val.1,top_unique ?_,fun i => i.val.2.property⟩
  refine hs.trans (iSup_le fun i => iSup_le fun hi => Submodule.span_le.mpr ?_)
  exact Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)

/-- Decompose into monomials in a fixed set of homogeneous algebra and
module generators. In high content, a monomial of degree α vanishes and
all others belong to the sum of the other homogeneous pieces. -/
theorem high_vanish (hG : DirectSum.IsInternal G)
    {ι : Type*} [Fintype ι] (x : ι → R) (d : ι → Fin n → ℕ)
    (hx : Algebra.adjoin k (Set.range x) = ⊤)
    (a : Ideal R) (ha : ∀ e, (∀ i, 0 < content d e i) → mon x e ∈ a)
    (hm : ∀ e β, ∀ z ∈ G β, mon x e • z ∈ G (content d e + β))
    (h : ℕ) (hh : ∀ r ∈ a ^ h, ∀ z : U, r • z = 0) :
    ∃ c : ℕ, ∀ α : Fin n → ℕ, (∀ i, c ≤ α i) → G α = ⊥ := by
  classical
  obtain ⟨hi,hs⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp hG
  obtain ⟨γ,hγ,y,shift,hy,hshift⟩ := graded_generators (R:=R) G hs
  let M := Finset.univ.sup (fun p : ι × Fin n => d p.1 p.2)
  let L := Finset.univ.sup (fun p : γ × Fin n => shift p.1 p.2)
  have hM (j i) : d j i ≤ M := Finset.le_sup (f:=fun p : ι × Fin n => d p.1 p.2)
    (Finset.mem_univ (j,i))
  have hL (j i) : shift j i ≤ L := Finset.le_sup (f:=fun p : γ × Fin n => shift p.1 p.2)
    (Finset.mem_univ (j,i))
  refine ⟨h * (Fintype.card (Fin n) * M) + L + 1,fun α hα => ?_⟩
  let rest := ⨆ β, ⨆ (_ : β ≠ α), G β
  have all (z : U) : z ∈ rest := by
    refine byMonomials x y hx hy (fun w => w ∈ rest) rest.zero_mem
      (fun _ _ => rest.add_mem) (fun c _ => rest.smul_mem c) ?_ z
    intro e j
    by_cases eq : content d e + shift j = α
    · have he : mon x e ∈ a ^ h := by
        apply highMonomial x a d ha M hM
        intro i
        have h₁ := hα i
        rw [← eq,Pi.add_apply] at h₁
        have h₂ := hL j i
        omega
      rw [hh _ he]
      exact rest.zero_mem
    · exact Submodule.mem_iSup_of_mem (content d e + shift j)
        (Submodule.mem_iSup_of_mem eq (hm e _ _ (hshift j)))
  exact eq_bot_iff.mpr fun z hz => Submodule.disjoint_def.mp (hi α) z hz (all z)

end Graded
end Divisibility.InvariantHomology
