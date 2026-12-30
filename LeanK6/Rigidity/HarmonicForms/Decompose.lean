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

public import LeanK6.ColoredSpheres.Cabling.Harmonic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

set_option autoImplicit false

/-! §4.1. Decomposition of semisimple representations into irreducible
ones, in the form used for the canonical representatives. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic
open Module

variable {G : Type} [Group G]

/-- There are no proper invariant subspaces. -/
def Simple {E : Type} [AddCommGroup E] [Module ℂ E] (ρ : G →* Module.End ℂ E) : Prop :=
  ∀ W : Submodule ℂ E, (∀ g x, x ∈ W → ρ g x ∈ W) → W = ⊥ ∨ W = ⊤

section Restrict
variable {E : Type} [AddCommGroup E] [Module ℂ E] (ρ : G →* Module.End ℂ E)
  (W : Submodule ℂ E) (hW : ∀ g x, x ∈ W → ρ g x ∈ W)

/-- The representation on an invariant subspace. -/
def onSub : G →* Module.End ℂ W where
  toFun g := (ρ g).restrict (hW g)
  map_one' := LinearMap.ext fun x => Subtype.ext (by
    change ρ 1 x.1 = x.1
    rw [map_one]; rfl)
  map_mul' g h := LinearMap.ext fun x => Subtype.ext (by
    change ρ (g*h) x.1 = ρ g (ρ h x.1)
    rw [map_mul]; rfl)

theorem onSub_apply (g : G) (x : W) : (onSub ρ W hW g x : E) = ρ g x.1 := rfl

theorem onSub_map {S : Submodule ℂ W} (hS : ∀ g x, x ∈ S → onSub ρ W hW g x ∈ S) (g : G) (x : E)
    (hx : x ∈ S.map W.subtype) : ρ g x ∈ S.map W.subtype := by
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨onSub ρ W hW g y,hS g y hy,rfl⟩

variable {ρ}

theorem Semisimple.onSub (h : Semisimple ρ) : Semisimple (onSub ρ W hW) := by
  intro S hS
  obtain ⟨V,c,hV⟩ := h (S.map W.subtype) (onSub_map ρ W hW hS)
  refine ⟨V.comap W.subtype,⟨?_,?_⟩,fun g x hx => hV g x.1 hx⟩
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    exact Subtype.ext (Submodule.disjoint_def.mp c.disjoint x.1 ⟨x,hx,rfl⟩ hx')
  · rw [codisjoint_iff,eq_top_iff]
    intro x _
    obtain ⟨_,⟨a,ha,rfl⟩,b,hb,e⟩ := Submodule.mem_sup.mp
      (c.sup_eq_top.symm ▸ Submodule.mem_top : x.1 ∈ S.map W.subtype ⊔ V)
    have hbW : b ∈ W := by
      have : b = x.1-a.1 := (sub_eq_of_eq_add' e.symm).symm
      rw [this]; exact W.sub_mem x.2 a.2
    exact Submodule.mem_sup.mpr ⟨a,ha,⟨b,hbW⟩,hb,Subtype.ext e⟩
end Restrict

section Induct

/-- The standard spaces. -/
abbrev Std (n : ℕ) : Type := EuclideanSpace ℂ (Fin n)

/-- A representation carried to an isomorphic space. -/
def moved {E D : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup D] [Module ℂ D]
    (ρ : G →* Module.End ℂ E) (e : E ≃ₗ[ℂ] D) : G →* Module.End ℂ D where
  toFun g := e.toLinearMap ∘ₗ ρ g ∘ₗ e.symm.toLinearMap
  map_one' := LinearMap.ext fun x => by
    rw [map_one]; exact e.apply_symm_apply x
  map_mul' g h := LinearMap.ext fun x => by
    rw [map_mul]
    change e (ρ g (ρ h (e.symm x))) = e (ρ g (e.symm (e (ρ h (e.symm x)))))
    rw [e.symm_apply_apply]

theorem moved_apply {E D : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup D] [Module ℂ D]
    (ρ : G →* Module.End ℂ E) (e : E ≃ₗ[ℂ] D) (g : G) (x : E) : e (ρ g x) = moved ρ e g (e x) := by
  change _ = e (ρ g (e.symm (e x)))
  rw [e.symm_apply_apply]

theorem Simple.moved {E D : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup D] [Module ℂ D]
    {ρ : G →* Module.End ℂ E} (h : Simple ρ) (e : E ≃ₗ[ℂ] D) : Simple (moved ρ e) := by
  intro W hW
  rcases h (W.comap e.toLinearMap) (fun g x hx => by
    change e (ρ g x) ∈ W
    rw [moved_apply]; exact hW g _ hx) with b | t
  · left
    rw [eq_bot_iff]
    intro x hx
    have : e.symm x ∈ W.comap e.toLinearMap := by
      change e (e.symm x) ∈ W
      rwa [e.apply_symm_apply]
    rw [b] at this
    have z : e.symm x = 0 := this
    exact (LinearEquiv.map_eq_zero_iff e.symm).mp z
  · right
    rw [eq_top_iff]
    intro x _
    have : e.symm x ∈ W.comap e.toLinearMap := by rw [t]; exact Submodule.mem_top
    have := this
    change e (e.symm x) ∈ W at this
    rwa [e.apply_symm_apply] at this

/-- Induction over semisimple representations. -/
theorem semisimple_induct {motive : ∀ (E : Type) [AddCommGroup E] [Module ℂ E]
      [FiniteDimensional ℂ E], (G →* Module.End ℂ E) → Prop}
    (zero : ∀ (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [Subsingleton E]
      (ρ : G →* Module.End ℂ E), motive E ρ)
    (simple : ∀ n (ρ : G →* Module.End ℂ (Std (n+1))), Simple ρ → motive (Std (n+1)) ρ)
    (sum : ∀ (E D : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
      [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D] (ρ : G →* Module.End ℂ E)
      (σ : G →* Module.End ℂ D), Semisimple ρ → Semisimple σ → motive E ρ → motive D σ →
        motive (E × D) (sumRep ρ σ))
    (iso : ∀ (E D : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
      [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D] (ρ : G →* Module.End ℂ E)
      (σ : G →* Module.End ℂ D) (e : E ≃ₗ[ℂ] D), (∀ g x, e (ρ g x) = σ g (e x)) →
        motive E ρ → motive D σ) :
    ∀ (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (ρ : G →* Module.End ℂ E),
      Semisimple ρ → motive E ρ := by
  have main : ∀ (N : ℕ) (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
      (ρ : G →* Module.End ℂ E), finrank ℂ E = N → Semisimple ρ → motive E ρ := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro E _ _ _ ρ hN h
    by_cases s : Simple ρ
    · cases N with
      | zero =>
        have := finrank_zero_iff.mp hN
        exact zero E ρ
      | succ n =>
        let e : E ≃ₗ[ℂ] Std (n+1) := LinearEquiv.ofFinrankEq _ _ (by rw [hN]; simp)
        refine iso (Std (n+1)) E (moved ρ e) ρ e.symm (fun g x => ?_) (simple n _ (s.moved e))
        change e.symm (e (ρ g (e.symm x))) = _
        rw [e.symm_apply_apply]
    · simp only [Simple] at s
      push Not at s
      obtain ⟨W,hW,nb,nt⟩ := s
      obtain ⟨U,c,hU⟩ := h W hW
      have fW : finrank ℂ W < N := by
        rw [← hN]; exact Submodule.finrank_lt nt
      have fU : finrank ℂ U < N := by
        rw [← hN]
        refine Submodule.finrank_lt fun t => nb ?_
        have := c.disjoint
        rwa [t,disjoint_top] at this
      have sW := h.onSub W hW
      have sU := h.onSub U hU
      refine iso (W × U) E (sumRep (onSub ρ W hW) (onSub ρ U hU)) ρ
        (Submodule.prodEquivOfIsCompl W U c) (fun g x => ?_)
        (sum W U _ _ sW sU (ih _ fW W _ rfl sW) (ih _ fU U _ rfl sU))
      rw [Submodule.coe_prodEquivOfIsCompl',Submodule.coe_prodEquivOfIsCompl',map_add]
      rfl
  intro E _ _ _ ρ h
  exact main _ E ρ rfl h
end Induct

section Socle
variable {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  {ρ : G →* Module.End ℂ E}

/-- A representation is semisimple when its irreducible subrepresentations
have complements. -/
theorem semisimple_of_simple (h : ∀ W : Submodule ℂ E, ∀ hW : ∀ g x, x ∈ W → ρ g x ∈ W, W ≠ ⊥ →
      Simple (onSub ρ W hW) → ∃ U : Submodule ℂ E, IsCompl W U ∧ ∀ g x, x ∈ U → ρ g x ∈ U) :
    Semisimple ρ := by
  have main : ∀ (N : ℕ) (S : Submodule ℂ E), finrank ℂ S = N → (∀ g x, x ∈ S → ρ g x ∈ S) →
      ∃ U : Submodule ℂ E, IsCompl S U ∧ ∀ g x, x ∈ U → ρ g x ∈ U := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro S hN hS
    rcases eq_or_ne S ⊥ with rfl | nz
    · exact ⟨⊤,isCompl_bot_top,fun _ _ _ => Submodule.mem_top⟩
    -- a minimal invariant subspace
    have ex : ∃ n, ∃ W : Submodule ℂ E, finrank ℂ W = n ∧ W ≠ ⊥ ∧ W ≤ S ∧
        ∀ g x, x ∈ W → ρ g x ∈ W := ⟨_,S,rfl,nz,le_rfl,hS⟩
    classical
    obtain ⟨W,fW,nW,lW,hW⟩ := Nat.find_spec ex
    have small : ∀ V : Submodule ℂ E, V ≤ W → (∀ g x, x ∈ V → ρ g x ∈ V) → V = ⊥ ∨ V = W := by
      intro V lV hV
      rcases eq_or_ne V ⊥ with b | nV
      · exact Or.inl b
      · right
        refine Submodule.eq_of_le_of_finrank_le lV ?_
        rw [fW]
        exact Nat.find_min' ex ⟨V,rfl,nV,lV.trans lW,hV⟩
    have sW : Simple (onSub ρ W hW) := by
      intro V hV
      rcases small (V.map W.subtype) (Submodule.map_subtype_le W V) (onSub_map ρ W hW hV) with b | t
      · left
        rw [eq_bot_iff]
        intro x hx
        have : x.1 ∈ V.map W.subtype := ⟨x,hx,rfl⟩
        rw [b] at this
        exact Subtype.ext this
      · right
        rw [eq_top_iff]
        intro x _
        have : x.1 ∈ V.map W.subtype := by rw [t]; exact x.2
        obtain ⟨y,hy,e⟩ := this
        rwa [← Subtype.ext e]
    obtain ⟨M,c,hM⟩ := h W hW nW sW
    have lt : S ⊓ M < S := by
      refine lt_of_le_of_ne inf_le_left fun e => nW ?_
      have : W ≤ M := lW.trans (inf_eq_left.mp e)
      exact disjoint_self.mp (c.disjoint.mono_right this)
    obtain ⟨U,c',hU⟩ := ih _ (by rw [← hN]; exact Submodule.finrank_lt_finrank_of_lt lt) (S ⊓ M) rfl
      fun g x hx => ⟨hS g x hx.1,hM g x hx.2⟩
    refine ⟨U ⊓ M,⟨?_,?_⟩,fun g x hx => ⟨hU g x hx.1,hM g x hx.2⟩⟩
    · rw [Submodule.disjoint_def]
      intro x hx hx'
      exact Submodule.disjoint_def.mp c'.disjoint x ⟨hx,hx'.2⟩ hx'.1
    · rw [codisjoint_iff,eq_top_iff]
      intro v _
      obtain ⟨d,hd,n,hn,rfl⟩ := Submodule.mem_sup.mp
        (c.sup_eq_top.symm ▸ Submodule.mem_top : v ∈ W ⊔ M)
      obtain ⟨s,hs,u,hu,rfl⟩ := Submodule.mem_sup.mp
        (c'.sup_eq_top.symm ▸ Submodule.mem_top : n ∈ (S ⊓ M) ⊔ U)
      have hu' : u ∈ M := by
        have : u = s+u-s := (add_sub_cancel_left s u).symm
        rw [this]; exact M.sub_mem hn hs.2
      exact Submodule.mem_sup.mpr ⟨d+s,S.add_mem (lW hd) hs.1,u,⟨hu,hu'⟩,add_assoc _ _ _⟩
  intro S hS
  exact main _ S rfl hS
end Socle

end LeanK6.PeriodMaps.Harmonic
end
