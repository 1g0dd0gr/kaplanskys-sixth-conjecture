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

public import LeanK6.ColoredSpheres.BarComplex.Fiber

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# §3.4: a finite image substitute for the identity on a bar resolution

Compress degree by degree, lifting only finitely many generators of
the image needed for the next differential. This avoids any assumption
that the bar terms themselves are Noetherian.
-/
noncomputable section
open Module LinearMap
namespace LeanK6.ColoredSpheres.Bar
variable {T : Type*} [Ring T] [IsNoetherianRing T]

theorem fg_down {M : Type*} [AddCommGroup M] [Module T M] {L N : Submodule T M}
    (h : L ≤ N) (hn : N.FG) : L.FG := by
  haveI := isNoetherian_of_fg_of_noetherian N hn
  apply Module.Finite.iff_fg.mp
  exact Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

theorem fg_liftRange {A B P : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup P]
    [Module T A] [Module T B] [Module T P] [Projective T P]
    (b : A →ₗ[T] B) (f : P →ₗ[T] B) (hf : range f ≤ range b) (fin : (range f).FG) :
    ∃ u : P →ₗ[T] A, b.comp u = f ∧ (range u).FG := by
  obtain ⟨n,v,hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp fin
  have h (i : Fin n) : v i ∈ range b := by
    apply hf
    rw [← hv]
    exact Submodule.subset_span (Set.mem_range_self i)
  choose w hw using fun i => show ∃ x, b x = v i from h i
  let W := Submodule.span T (Set.range w)
  have hW : W.FG := Submodule.fg_iff_exists_fin_generating_family.mpr ⟨n,w,rfl⟩
  have hw' : range (b.comp W.subtype) = range f := by
    rw [range_comp,Submodule.range_subtype,show W = Submodule.span T (Set.range w) from rfl,Submodule.map_span,
      ← Set.range_comp,show b ∘ w = v from funext hw,hv]
  obtain ⟨u,hu⟩ := lift_range (b.comp W.subtype) f fun x => by rw [hw']; exact mem_range_self _ _
  refine ⟨W.subtype.comp u,hu,?_⟩
  exact fg_down (range_comp_le_range _ _) (by rw [Submodule.range_subtype]; exact hW)

variable {Q : ℕ → Type*} [∀ n, AddCommGroup (Q n)] [∀ n, Module T (Q n)]
  [∀ n : ℕ, Projective T (Q (n+1))]
  (b : ∀ n, Q (n+1) →ₗ[T] Q n)
  (bq : ∀ n, range (b (n+1)) = ker (b n))

include bq in
theorem compress (fin : (⊤ : Submodule T (Q 0)).FG) (n : ℕ) :
    ∃ (g : Q n →ₗ[T] Q n) (s : Q n →ₗ[T] Q (n+1))
      (u : Q (n+1) →ₗ[T] Q (n+1)) (v : Q (n+1) →ₗ[T] Q (n+2)),
      (b n).comp u = g.comp (b n) ∧
      (b (n+1)).comp v = LinearMap.id - u - s.comp (b n) ∧ (range u).FG := by
  have step (m : ℕ) (g : Q m →ₗ[T] Q m) (s : Q m →ₗ[T] Q (m+1))
      (fg : (range g).FG) (l : range (g.comp (b m)) ≤ range (b m))
      (h : ∀ x, b m (s (b m x)) = b m x - g (b m x)) :
      ∃ (u : Q (m+1) →ₗ[T] Q (m+1)) (v : Q (m+1) →ₗ[T] Q (m+2)),
      (b m).comp u = g.comp (b m) ∧
      (b (m+1)).comp v = LinearMap.id - u - s.comp (b m) ∧ (range u).FG := by
    obtain ⟨u,hu,fu⟩ := fg_liftRange (b m) _ l (fg_down (range_comp_le_range _ _) fg)
    let w : Q (m+1) →ₗ[T] Q (m+1) := LinearMap.id - u - s.comp (b m)
    have hw (x : Q (m+1)) : w x ∈ range (b (m+1)) := by
      rw [bq,mem_ker]
      have hh : b m (u x) = g (b m x) := LinearMap.congr_fun hu x
      simp only [w,LinearMap.sub_apply,id_apply,comp_apply,map_sub,h,hh,sub_self]
    obtain ⟨v,hv⟩ := lift_range (b (m+1)) w hw
    exact ⟨u,v,hu,hv,fu⟩
  induction n with
  | zero =>
    exact ⟨LinearMap.id,0,step 0 LinearMap.id 0 (by rw [range_id]; exact fin) le_rfl
      (by intro x;rw [LinearMap.zero_apply,map_zero,id_apply,sub_self])⟩
  | succ n ih =>
    obtain ⟨g,s,u,v,hu,hv,fu⟩ := ih
    have hb (x : Q (n+2)) : b n (b (n+1) x) = 0 := by
      rw [← mem_ker,← bq]
      exact mem_range_self _ _
    refine ⟨u,v,step (n+1) u v fu ?_ ?_⟩
    · rintro _ ⟨x,rfl⟩
      rw [bq,mem_ker,comp_apply,← comp_apply,hu,comp_apply,hb,map_zero]
    · intro x
      rw [← comp_apply,hv]
      simp only [LinearMap.sub_apply,id_apply,comp_apply,hb,map_zero,sub_zero]

end LeanK6.ColoredSpheres.Bar

