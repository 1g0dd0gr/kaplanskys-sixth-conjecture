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

public import LeanK6.ColoredSpheres.InvariantHomology.Simple

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal LeanK6.TraceBounds.AntipodeTrace
open LeanK6.ColoredSpheres.Braid.Tails
variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

variable {A : Type*} [Ring A] [Algebra k A] {ρ : J →ₐ[k] Module.End k A}
  {δ : A →ₐ[k] A} {W : Submodule k A}

variable {N a : ℕ} {f : Module.End k A}

def window (W : Submodule k A) (N a : ℕ) : Submodule k A :=
  ⨆ i : Fin a, W ^ (N+i)

theorem window_le : window W N a ≤ upper W N :=
  iSup_le fun i => pow_le_upper (Nat.le_add_right N i.val)

theorem window_stable (G : Generated ρ δ W) (N a : ℕ) : Stable ρ (window W N a) := by
  intro g x hx
  suffices h : window W N a ≤ (window W N a).comap (ρ g) from h hx
  exact iSup_le fun i z hz => Submodule.mem_iSup_of_mem i (G.pow (N+i) g z hz)

def periodMap (W : Submodule k A) (N a : ℕ) (f : Module.End k A) :
    window W N a →ₗ[k] Wrapped W N f :=
  (differences W N f).mkQ.comp (Submodule.inclusion window_le)

variable (F : Shift ρ W N a f) (G : Generated ρ δ W) (ha : 0 < a)

include F ha in
theorem period_onto : Function.Surjective (periodMap W N a f) := by
  apply LinearMap.range_eq_top.mp
  apply wrapped_induction
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn x hx
    by_cases hlt : n < N+a
    · have hxV : x ∈ window W N a := by
        have h : W ^ n ≤ window W N a := by
          have := le_iSup (fun i : Fin a => W ^ (N+i)) ⟨n-N,by omega⟩
          simpa only [window,Nat.add_sub_cancel' hn] using this
        exact h hx
      exact ⟨⟨x,hxV⟩,rfl⟩
    · have he : n = (n-a)+a := by omega
      obtain ⟨y,hy,rfl⟩ := F.onto (n-a) (by omega) x (he ▸ hx)
      have h := F.identify ⟨y,pow_le_upper (by omega) hy⟩
      exact h ▸ ih (n-a) (by omega) (by omega) y hy

variable [CharZero k]

include F G ha in
/-- A vector in the image of T−1 supported in one initial period vanishes.
For each residue separately, the coefficients of a preimage recur under T,
and finite support forces that entire sequence to vanish. -/
theorem period_inj : Function.Injective (periodMap W N a f) := by
  obtain ⟨c,hc,hc',hc0,hfin,hall⟩ := components G
  rw [← LinearMap.ker_eq_bot,eq_bot_iff]
  intro x hx
  have hq : Submodule.Quotient.mk (p:=differences W N f) (Submodule.inclusion window_le x) = 0 :=
    LinearMap.mem_ker.mp hx
  obtain ⟨y,hy,he⟩ := mem_differences.mp ((Submodule.Quotient.mk_eq_zero _).mp hq)
  change f y - y = x.val at he
  have shift (n : ℕ) (hn : N ≤ n) : c (n+a) (f y) = f (c n y) := by
    refine upper_eq (u:=(c (n+a)).comp f) (v:=f.comp (c n)) (fun m hm z hz => ?_) hy
    change c _ (f z) = f (c _ z)
    by_cases h : n = m
    · subst m
      rw [hc' _ z hz,hc' _ _ (F.maps n hn z hz)]
    · rw [hc0 n m h z hz,map_zero,hc0 _ _ (by omega) _ (F.maps m hm z hz)]
  have next (n : ℕ) (hn : N ≤ n) : f (c n y) = c (n+a) y := by
    have hzero : window W N a ≤ LinearMap.ker (c (n+a)) :=
      iSup_le fun i z hz => hc0 (n+a) (N+i) (by omega) z hz
    have h := congrArg (c (n+a)) he
    rw [map_sub,shift n hn,LinearMap.mem_ker.mp (hzero x.property)] at h
    exact sub_eq_zero.mp h
  have zero (m : ℕ) : ∀ n, N ≤ n → c (n+m*a) y = 0 → c n y = 0 := by
    induction m with
    | zero => intro n _ h; simpa using h
    | succ m ih =>
      intro n hn h
      apply ih n hn
      apply F.kernel _ (show N ≤ n+m*a by omega) _ (hc _ _)
      rw [next _ (by omega)]
      rwa [Nat.succ_mul,← Nat.add_assoc] at h
  have hy0 : y = 0 := by
    obtain ⟨m,hm⟩ := hfin y
    apply hall
    intro n
    by_cases h : N ≤ n
    · exact zero m n h (hm _ (by nlinarith))
    · exact upper_eq (u:=c n) (v:=0) (fun i hi z hz => hc0 n i (by omega) z hz) hy
  apply Subtype.ext
  change x.val = 0
  rw [← he,hy0,map_zero,sub_zero]

def periodEquiv (F : Shift ρ W N a f) (G : Generated ρ δ W) (ha : 0 < a) :
    window W N a ≃ₗ[k] Wrapped W N f :=
  LinearEquiv.ofBijective _ ⟨period_inj F G ha,period_onto F ha⟩

include F G ha in
theorem period_direct :
    ∃ E : (DirectSum (Fin a) fun i => ↥(W ^ (N+i) : Submodule k A)) ≃ₗ[k] Wrapped W N f,
      ∀ x, E x = periodMap W N a f
        ⟨DirectSum.coeLinearMap (fun i : Fin a => W ^ (N+i)) x,by
          rw [window,← DirectSum.range_coeLinearMap]
          exact LinearMap.mem_range_self _ _⟩ := by
  have inj : Function.Injective (fun i : Fin a => (2:k)^(N+i)) := by
    intro i j h
    have h' : ((2^(N+i.val) : ℕ) : k) = ((2^(N+j.val) : ℕ) : k) := by push_cast; exact h
    have he := Nat.pow_right_injective le_rfl (Nat.cast_injective h')
    exact Fin.ext (Nat.add_left_cancel he)
  let D := fun i : Fin a => (W ^ (N+i) : Submodule k A)
  have ind : iSupIndep D :=
    ((Module.End.eigenspaces_iSupIndep δ.toLinearMap).comp inj).mono fun i x hx =>
      Module.End.mem_eigenspace_iff.mpr (G.power _ x hx)
  let r := LinearEquiv.ofInjective (DirectSum.coeLinearMap D) ind.dfinsupp_lsum_injective
  let e : LinearMap.range (DirectSum.coeLinearMap D) ≃ₗ[k] window W N a :=
    LinearEquiv.ofEq _ _ DirectSum.range_coeLinearMap
  exact ⟨(r.trans e).trans (periodEquiv F G ha),fun _ => rfl⟩

include F G ha in
theorem period_finite : Module.Finite k (Wrapped W N f) := by
  have : ∀ i : Fin a, Module.Finite k ↥(W ^ (N+i) : Submodule k A) :=
    fun i => Module.Finite.iff_fg.mpr (G.fg.pow _)
  obtain ⟨E,_⟩ := period_direct F G ha
  let D := DirectSum.linearEquivFunOnFintype k (Fin a)
    (fun i => ↥(W ^ (N+i) : Submodule k A))
  exact Module.Finite.of_surjective (D.symm.trans E).toLinearMap (D.symm.trans E).surjective

include F G ha in
theorem period_nontrivial (hn : NoTail W ⊥) : Nontrivial (Wrapped W N f) := by
  obtain ⟨x,hx,hne⟩ := Set.not_subset.mp
    (show ¬ (↑(W ^ N : Submodule k A) : Set A) ⊆ (⊥ : Submodule k A) from hn N)
  have hw : x ∈ window W N a := by
    have h : W ^ N ≤ window W N a := by
      simpa [window] using (le_iSup (fun i : Fin a => W ^ (N+i)) ⟨0,ha⟩)
    exact h hx
  refine ⟨periodMap W N a f ⟨x,hw⟩,periodMap W N a f 0,fun he => hne ?_⟩
  exact congrArg Subtype.val (period_inj F G ha he)

include F G ha in
theorem period_invariant {σ : J →ₐ[k] Module.End k (Wrapped W N f)}
    (H : ∀ g x, σ g ((differences W N f).mkQ x) =
      (differences W N f).mkQ ⟨ρ g x.val,upper_stable G N g x.val x.property⟩)
    {y : Wrapped W N f} (hy : y ≠ 0) (hinv : ∀ g, σ g y = counit (R:=k) g • y) :
    ∃ x ∈ upper W N, x ≠ (0 : A) ∧ ∀ g, ρ g x = counit (R:=k) g • x := by
  obtain ⟨x,rfl⟩ := period_onto F ha y
  refine ⟨x.val,window_le x.property,fun hz => hy ?_, fun g => ?_⟩
  · exact (congrArg (periodMap W N a f) (show x = 0 from Subtype.ext hz)).trans (map_zero _)
  · let z : window W N a := ⟨ρ g x.val,window_stable G N a g x.val x.property⟩
    have he : periodMap W N a f z = periodMap W N a f (counit (R:=k) g • x) := by
      rw [map_smul,← hinv g]
      exact (H g (Submodule.inclusion window_le x)).symm
    exact congrArg Subtype.val (period_inj F G ha he)

end Divisibility.InvariantHomology
