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

public import LeanK6.ColoredSpheres.RelativeHomology.Meridians

@[expose] public section

/-! # An extra coordinate for an affine cocycle

This linear action records both the given representation and the
translation part of a group cocycle. Its kernel is the affine kernel.
In particular a finite image on a punctured chart gives an affine fixed
point there by averaging.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Edge.Based
open Module Constituent Crossing
set_option maxHeartbeats 650000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 5600
set_option synthInstance.maxHeartbeats 140000

variable {K V G C : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Group G] [Group C] (P : Period K G V)

def upper : G →* End K (V × K) where
  toFun g :=
    { toFun := fun x => (P.T g x.1 + x.2 • P.b g, x.2)
      map_add' := by
        rintro ⟨x,u⟩ ⟨y,v⟩
        simp [add_smul,add_assoc,add_left_comm,add_comm]
      map_smul' := by
        rintro c ⟨x,t⟩
        simp [smul_add,mul_smul] }
  map_one' := by
    apply LinearMap.ext
    intro x
    change (P.T 1 x.1 + x.2 • P.b 1,x.2) = x
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    change (P.T (g*h) x.1 + x.2 • P.b (g*h),x.2) =
      (P.T g (P.T h x.1 + x.2 • P.b h) + x.2 • P.b g,x.2)
    apply Prod.ext
    · simp only [P.cross,map_mul,mul_apply_eq_comp,map_add,map_smul,smul_add]
      abel
    · rfl

def action : G →* ((V × K) ≃ₗ[K] (V × K)) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv K (V × K)).toMonoidHom.comp
    (upper P).toHomUnits

theorem action_apply (g : G) (x : V × K) :
    action P g x = (P.T g x.1 + x.2 • P.b g,x.2) := rfl

theorem action_one (g : G) : action P g = 1 ↔ g ∈ P.kernel := by
  constructor
  · intro h v
    have e := congrArg (fun f : (V × K) ≃ₗ[K] (V × K) => (f (v,1)).1) h
    change P.T g v + (1 : K) • P.b g = v at e
    rwa [one_smul] at e
  · intro h
    obtain ⟨lin,tr⟩ := (P.mem_kernel g).mp h
    apply LinearEquiv.ext
    intro x
    rw [action_apply,lin,tr,smul_zero,add_zero,one_apply_eq_self]
    rfl

theorem fixed_of_finite [CharZero K] (f : C →* G)
    (fin : (Set.range ((action P).comp f)).Finite) :
    ∃ v, ∀ g, P.act (f g) v = v := by
  let R := (action P).comp f
  letI : Finite R.range := fin
  letI : Finite (C ⧸ R.ker) := Finite.of_injective _
    (QuotientGroup.quotientKerEquivRange R).injective
  apply (P.pull f).principal_iff.mp
  apply (P.pull f).principal_of_quotient R.ker
  · intro g h
    exact (action_one P (f g)).mp h
  exact fun Q _ => Q.finite_group

theorem peripheral_fixed {s : Set G}
    (h : Cochain.cls P ∈ Cochain.localKernel P.T
      (axes (fun _ : s => 1) (meridian s))) {t : G} (ht : t ∈ s) :
    ∃ v, P.act t v = v := by
  let f := axes (fun _ : s => 1) (meridian s)
  let i : Σ _ : s, Fin 1 := ⟨⟨t,ht⟩,0⟩
  obtain ⟨v,hv⟩ := (P.pull (f i)).principal_iff.mp ((Cochain.in_localKernel P f).mp h i)
  refine ⟨v,?_⟩
  have eq : f i (Multiplicative.ofAdd 1) = t := by
    change meridian s ⟨t,ht⟩ ((axis (0 : Fin 1)) ^ (1 : ℤ)) = t
    rw [zpow_one, meridian_axis]
  have w : P.act (f i (Multiplicative.ofAdd 1)) v = v := hv _
  rwa [eq] at w

theorem action_power {s : Set G}
    (h : Cochain.cls P ∈ Cochain.localKernel P.T
      (axes (fun _ : s => 1) (meridian s))) {t : G} (ht : t ∈ s)
    (r : ℕ) (power : P.T (t^r) = 1) : (action P t)^r = 1 := by
  obtain ⟨v,hv⟩ := peripheral_fixed P h ht
  rw [← map_pow,action_one,P.mem_kernel]
  exact ⟨power,by simpa [Period.act,power] using P.single_period_pow t v hv r⟩

end LeanK6.PeriodMaps.Sphere.LocalSystems.Edge.Based
end
