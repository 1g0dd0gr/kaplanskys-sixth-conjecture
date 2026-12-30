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

public import LeanK6.ColoredSpheres.Cabling.Generators
public import LeanK6.Rigidity.PeriodMaps.RawVertex

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000

/-! §4.4. A four-pointed sphere among the iterated boundary components.
Its marks are lists of leaves. The marks which follow the outside of the
disk come first after a motion of the leaves, and the word in the new
order is cut at the four lists. The restriction of the class is the row
of this word, up to the colour-preserving braid between two arrivals. -/
noncomputable section
namespace LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon Atlas
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open DiskBraids DiskBraids.Cable
open Harmonic
open scoped unitInterval

section Front
variable {r : ℕ}

theorem exists_pass (b : ℕ) : ∀ a n, n = a+b → ∃ v : Disk n, BlockTrack b a n v := by
  intro a
  induction a with
  | zero =>
    intro n h
    obtain rfl : n = b := by omega
    exact ⟨1,.nil⟩
  | succ a ih =>
    intro n h
    obtain ⟨n,rfl⟩ : ∃ n', n = n'+1 := ⟨a+b,by omega⟩
    obtain ⟨g,hg⟩ := ih n (by omega)
    exact ⟨_,.step hg (by omega)⟩

/-- The marks in front of all the disks are moved behind them. -/
theorem band_front {t n : ℕ} {β : ℕ → ℕ} (hβ : Cuts β t n) :
    ∃ (v : Disk n) (hγ : Cuts (fun k => β k-β 0) t n),
      (conjDisk r v).comp (band r hβ) = band r hγ := by
  have h₀ : β 0 ≤ n := (hβ.le (Nat.zero_le t) le_rfl).trans hβ.last
  obtain ⟨v,hv⟩ := exists_pass (n-β 0) (β 0) n (by omega)
  have hγ : Cuts (fun k => β k-β 0) t n := by
    constructor
    · intro a b hab hb
      have h₁ := hβ.le (Nat.zero_le a) (by omega : a ≤ t)
      have h₂ := hβ.mono a b hab hb
      change β a-β 0 < β b-β 0
      omega
    · have := hβ.last
      omega
  refine ⟨v,hγ,band_unique hγ _ fun a b hab hb => ?_⟩
  have h₁ := hβ.le (Nat.zero_le a) (by omega : a ≤ t)
  have h₂ := hβ.mono a b hab hb
  have h₃ := (hβ.le hb le_rfl).trans hβ.last
  have k := pass_back (r := r) hv (x := β a-β 0) (y := β b-β 0) (by omega) (by omega)
  rw [show β 0+(β a-β 0) = β a by omega,show β 0+(β b-β 0) = β b by omega] at k
  rw [MonoidHom.comp_apply,band_geo hβ hab hb,k]

end Front

/-- A word cut at three places. -/
theorem split_word {α : Type*} (q : List α) {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hz : z ≤ q.length) : ∃ a b c l : List α, a ++ (b ++ (c ++ l)) = q ∧ a.length = x ∧
      a.length+b.length = y ∧ a.length+b.length+c.length = z := by
  refine ⟨q.take x,(q.drop x).take (y-x),(q.drop y).take (z-y),q.drop z,?_,?_,?_,?_⟩
  · have h₁ : (q.drop y).take (z-y) ++ q.drop z = q.drop y := by
      have e : q.drop z = (q.drop y).drop (z-y) := by
        rw [List.drop_drop,show y+(z-y) = z by omega]
      rw [e,List.take_append_drop]
    have h₂ : (q.drop x).take (y-x) ++ q.drop y = q.drop x := by
      have e : q.drop y = (q.drop x).drop (y-x) := by
        rw [List.drop_drop,show x+(y-x) = y by omega]
      rw [e,List.take_append_drop]
    rw [h₁,h₂,List.take_append_drop]
  all_goals
    simp only [List.length_take,List.length_drop]
    omega

section Dual
variable {X W : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {G A H : Type} [Group G] [Group A] [Group H] (u : Period ℂ G (Dual ℂ X))

/-- The transposed parallel transport of a loop. -/
def backward (P : G) : X ≃ₗ[ℂ] X where
  toFun := primal u.T P⁻¹
  map_add' := map_add _
  map_smul' := map_smul _
  invFun := primal u.T P
  left_inv x := by
    change (primal u.T P * primal u.T P⁻¹) x = x
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  right_inv x := by
    change (primal u.T P⁻¹ * primal u.T P) x = x
    rw [← map_mul,inv_mul_cancel,map_one]
    rfl

theorem backward_read (P : G) (φ : Dual ℂ X) (x : X) : φ (backward u P x) = u.T P φ x := by
  change φ (primal u.T P⁻¹ x) = _
  rw [primal_apply,inv_inv]

/-- A restriction read along two paths which differ by a loop. -/
def uncutOf (b : BasedRestriction u H (Dual ℂ W)) (F : W ≃ₗ[ℂ] X)
    (hF : b.fiber = F.toLinearMap.dualMap) (ψ : A →* G) (f : H →* A)
    (onto : Function.Surjective f) (P : G) (path : ∀ x, ψ (f x) = P * b.f x * P⁻¹) :
    Uncut (u.pull ψ) b.period (primal b.T) where
  f := f
  onto := onto
  a := (backward u P).trans F.symm
  ρ := primal (u.pull ψ).T
  dual := dual_primal _
  flat g x := by
    apply (evalEquiv ℂ W).injective
    apply LinearMap.ext
    intro η
    change η (F.symm (backward u P (primal (u.pull ψ).T (f g) x))) =
      η (primal b.T g (F.symm (backward u P x)))
    rw [primal_apply]
    have e₁ := backward_read u P (F.symm.toLinearMap.dualMap η) (primal (u.pull ψ).T (f g) x)
    have e₂ := backward_read u P (F.symm.toLinearMap.dualMap (b.T g⁻¹ η)) x
    change η (F.symm (backward u P (primal (u.pull ψ).T (f g) x))) = _ at e₁
    change b.T g⁻¹ η (F.symm (backward u P x)) = _ at e₂
    rw [e₁,e₂,primal_apply]
    have loop : (u.pull ψ).T (f g)⁻¹ * u.T P = u.T P * u.T (b.f g⁻¹) := by
      change u.T (ψ (f g)⁻¹) * u.T P = _
      rw [← map_inv f,path,← map_mul,← map_mul]
      congr 1
      group
    have back : F.symm.toLinearMap.dualMap (b.T g⁻¹ η) =
        u.T (b.f g⁻¹) (F.symm.toLinearMap.dualMap η) := by
      have q := b.flat g⁻¹ (F.symm.toLinearMap.dualMap η)
      have cancel : F.toLinearMap.dualMap (F.symm.toLinearMap.dualMap η) = η := by
        apply LinearMap.ext
        intro w
        change η (F.symm (F w)) = η w
        rw [F.symm_apply_apply]
      rw [hF,cancel] at q
      rw [← q]
      apply LinearMap.ext
      intro w
      change u.T (b.f g⁻¹) _ (F (F.symm w)) = _
      rw [F.apply_symm_apply]
    rw [back]
    exact LinearMap.congr_fun (LinearMap.congr_fun loop (F.symm.toLinearMap.dualMap η)) x
  offset := u.b P
  prism g := by
    apply LinearMap.ext
    intro x
    change u.b (ψ (f g)) x = b.fiber (u.b (b.f g)) (F.symm (backward u P x)) +
      (u.b P x - u.T (ψ (f g)) (u.b P) x)
    rw [hF]
    change _ = u.b (b.f g) (F (F.symm (backward u P x))) + _
    rw [F.apply_symm_apply,backward_read,path]
    have e : u.b (P * b.f g * P⁻¹) =
        u.T P (u.b (b.f g)) + (u.b P - u.T (P * b.f g * P⁻¹) (u.b P)) := by
      have h := u.cross (P * b.f g * P⁻¹) P
      rw [inv_mul_cancel_right,u.cross] at h
      have h' := congrArg (· - u.T (P * b.f g * P⁻¹) (u.b P)) h
      simp only [add_sub_cancel_right] at h'
      rw [← h']
      abel
    exact LinearMap.congr_fun e x

end Dual

end LeanK6.PeriodMaps.Family
end
