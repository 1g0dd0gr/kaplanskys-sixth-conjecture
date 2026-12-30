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

public import LeanK6.Rigidity.PeriodMaps.Edges
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

@[expose] public section

/-!
# The dimension hypothesis for boundary restriction

At level three the four-point presentation admits a semisimple rank-one system with a
nonprincipal crossed homomorphism whose pullback to every normalized boundary
component is principal. Thus boundary restriction can fail to be injective
in dimension one.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Four

open Node

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]

/-- Recover the crossed homomorphism by evaluating affine transport at
the origin. -/
def affinePeriod (f : G →* (V ≃ᵃ[K] V)) : Period K G V where
  T := {
    toFun := fun g => (f g).linear.toLinearMap
    map_one' := by rw [map_one]; rfl
    map_mul' := by intro g h; rw [map_mul]; rfl }
  b g := f g 0
  cross := by
    intro g h
    rw [map_mul,add_comm]
    change f g (f h 0) = (f g).linear (f h 0) + f g 0
    simpa only [vadd_eq_add,add_zero] using (f g).map_vadd (0 : V) (f h 0)

theorem affinePeriod_act (f : G →* (V ≃ᵃ[K] V)) (g : G) (x : V) :
    (affinePeriod f).act g x = f g x := by
  change (f g).linear x + f g 0 = f g x
  simpa only [vadd_eq_add,add_zero] using ((f g).map_vadd (0 : V) x).symm

def affineLine (s : Kˣ) (t : K) : K ≃ᵃ[K] K :=
  (AffineEquiv.constVAdd K K t) * (LinearEquiv.smulOfUnit s).toAffineEquiv

theorem affineLine_apply (s : Kˣ) (t x : K) : affineLine s t x = t + (s:K)*x := rfl

/-- Every affine map with nontrivial cube-root slope has cube one. -/
theorem cube (s : Kˣ) (hs : (s : K) ^ 3 = 1) (hne : (s:K) ≠ 1) (t : K) :
    affineLine s t ^ 3 = 1 := by
  have e : (s:K)^2 + (s:K) + 1 = 0 := by
    apply (mul_eq_zero.mp (show ((s:K)^2 + (s:K) + 1) * ((s:K)-1) = 0 from
      calc
        _ = (s:K)^3 - 1 := by ring
        _ = 0 := by rw [hs,sub_self])).resolve_right (sub_ne_zero.mpr hne)
  apply AffineEquiv.ext
  intro x
  change affineLine s t (affineLine s t (affineLine s t x)) = x
  simp only [affineLine_apply]
  calc
    _ = ((s:K)^2 + (s:K) + 1) * t + (s:K)^3 * x := by ring
    _ = x := by rw [hs,e,zero_mul,one_mul,zero_add]

theorem triangle_affine (s : Kˣ) (hs : (s:K) ^ 3 = 1) (hne : (s:K) ≠ 1) :
    ∃ f : Triangle 3 →* (K ≃ᵃ[K] K),
      f (a 3) = affineLine s 0 ∧ f (b 3) = affineLine s 1 := by
  have h2 : ((↑(s*s) : K)) ≠ 1 := by
    simp only [Units.val_mul]
    intro eq
    apply hne
    calc
      _ = (s:K)*(s:K)*(s:K) := by rw [eq,one_mul]
      _ = (s:K)^3 := by ring
      _ = 1 := hs
  have c2 : (↑(s*s) : K)^3 = 1 := by rw [Units.val_mul,mul_pow,hs,one_mul]
  refine (triangle_lift 3 _ _ (cube s hs hne 0) (cube s hs hne 1) ?_).exists
  have hprod : affineLine s 0 * affineLine s 1 = affineLine (s*s) (s:K) := by
    apply AffineEquiv.ext
    intro z
    change affineLine s 0 (affineLine s 1 z) = _
    simp only [affineLine_apply,Units.val_mul]
    ring
  rw [hprod]
  exact cube _ c2 h2 _

theorem rank_one_semisimple (p : Period K G K) : p.SplitAction := by
  intro W _
  by_cases h : W = ⊥
  · subst W
    exact ⟨⊤,isCompl_bot_top,fun _ _ _ => Submodule.mem_top⟩
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have top : W = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro y
    simpa only [smul_eq_mul,div_mul_cancel₀ _ hx'] using W.smul_mem (y / x) hx
  subst W
  refine ⟨⊥,isCompl_top_bot,?_⟩
  intro g x hx
  rw [Submodule.mem_bot] at hx
  rw [hx,map_zero]
  exact Submodule.zero_mem _

theorem nonprincipal_on_four [CharZero K] (s : Kˣ) (hs : (s : K) ^ 3 = 1)
    (hne : (s:K) ≠ 1) :
    ∃ p : Period K (Framed 3) K, p.SplitAction ∧
      (∀ i, p.T (rotation 3 i) = 1) ∧
      (∀ (δ : Frames 3 4) (c : Cusp),
        (p.pull (includeEdge (loop δ c) (loop_power δ c))).Principal) ∧
      ¬p.Principal := by
  obtain ⟨f,ha,hb⟩ := triangle_affine s hs hne
  let p := affinePeriod (f.comp (forget 3))
  refine ⟨p,rank_one_semisimple p,?_,?_,?_⟩
  · intro i
    change (f 1).linear.toLinearMap = _
    rw [map_one]
    rfl
  · exact fun δ c => (p.pull (includeEdge (loop δ c) (loop_power δ c))).finite_group
  · intro h
    obtain ⟨x,hx⟩ := p.principal_iff.mp h
    have h₀ := hx (zero 3)
    have h₁ := hx (one 3)
    rw [show p = affinePeriod (f.comp (forget 3)) from rfl, affinePeriod_act] at h₀ h₁
    change f (a 3) x = x at h₀
    change f (b 3) x = x at h₁
    rw [ha,affineLine_apply, zero_add] at h₀
    rw [hb,affineLine_apply, h₀] at h₁
    exact one_ne_zero (add_right_cancel (h₁.trans (zero_add x).symm))

/-- The example does not require an additional primitive-root hypothesis. -/
theorem no_boundary_detection (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ p : Period K (Framed 3) K, p.SplitAction ∧
      (∀ i, p.T (rotation 3 i) = 1) ∧
      (∀ (δ : Frames 3 4) (c : Cusp),
        (p.pull (includeEdge (loop δ c) (loop_power δ c))).Principal) ∧
      ¬p.Principal := by
  let ζ := rootEquiv K 3 (full 3)
  have h : (ζ : Kˣ) ^ 3 = 1 := (mem_rootsOfUnity 3 _).mp ζ.property
  refine nonprincipal_on_four (ζ : Kˣ) ?_ ?_
  · simpa only [Units.val_pow_eq_pow_val,Units.val_one] using congrArg Units.val h
  · intro eq
    have he : ζ = 1 := Subtype.ext (Units.ext eq)
    have hfull : full 3 = 1 := (rootEquiv K 3).map_eq_one_iff.mp he
    exact (one_ne_zero : (1 : ZMod 3) ≠ 0) (congrArg Multiplicative.toAdd hfull)

end LeanK6.PeriodMaps.Four
