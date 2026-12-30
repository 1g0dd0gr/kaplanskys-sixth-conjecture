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

public import LeanK6.Rigidity.FramedBraids.Split
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts
open LeanK6.ColoredSpheres.Braid
open Atlas Atlas.Punctures Geo Geo.PointCollisions Geo.Latitude Geo.Latitude.Ramification
open LocalSystems.Arithmetic.Curve
open scoped unitInterval Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false

variable {α : Type*} (p : List α)

def bare : Space p → Configuration p :=
  Quotient.lift (fun z : Ordered p.length => Geo.project (young p.get) z.1) (by
    intro z w e
    obtain ⟨s,rfl⟩ := (show ∃ s : young p.get, relabel s.val z = w from e)
    exact ((Geo.action (young p.get)).move_eq s z.1).symm)

theorem bare_cont : Continuous (bare p) :=
  (orbitMap p).continuous_iff.mpr ((ccont p).comp continuous_fst)

def forget : Γ p →* DiskBraids.colored p :=
  (artin p).toMonoidHom.comp (push (bare_cont p) (basepoint p))

@[simp] theorem forget_braid (b : DiskBraids.colored p) : forget p (braid p b) = b := by
  obtain ⟨a,ha⟩ := PathClasses.onto ((artin p).symm b)
  change artin p (push (bare_cont p) (basepoint p)
    (push (constantFrames_cont p) (Geo.base p) ((artin p).symm b))) = b
  rw [←ha,push_loop,push_loop]
  have ee : (a.map (constantFrames_cont p)).map (bare_cont p) = a := by
    apply Path.ext
    funext u
    change bare p (constantFrames p (a u)) = a u
    exact Quotient.inductionOn (a u) (fun _ => rfl)
  rw [ee,ha,MulEquiv.apply_symm_apply]

@[simp] theorem forget_wind (z : Torus.Wind (Fin p.length)) : forget p (wind p z) = 1 := by
  rw [← fiber_wind]
  obtain ⟨a,ha⟩ := PathClasses.onto (Torus.group (Fin p.length) z)
  change artin p (push (bare_cont p) (basepoint p)
    (push (fiber_cont p) (Torus.base (Fin p.length)) (Torus.group (Fin p.length) z))) = 1
  rw [←ha,push_loop,push_loop]
  have ee : (a.map (fiber_cont p)).map (bare_cont p) = Path.refl (Geo.base p) := by
    apply Path.ext
    rfl
  rw [ee,show PathClasses.loop (Path.refl (Geo.base p)) = 1 from PathClasses.refl (Geo.base p),map_one]

theorem braid_wind_injective :
    Function.Injective (fun bz : DiskBraids.colored p × Torus.Wind (Fin p.length) =>
      braid p bz.1 * wind p bz.2) := by
  rintro ⟨b,z⟩ ⟨b',z'⟩ e
  change braid p b * wind p z = braid p b' * wind p z' at e
  have h : b=b' := by simpa only [map_mul,forget_braid,forget_wind,mul_one] using (congrArg (forget p) e)
  subst b'
  exact Prod.ext rfl (wind_injective p (mul_left_cancel e))

def braidWindEquiv : (DiskBraids.colored p × Torus.Wind (Fin p.length)) ≃ Γ p :=
  Equiv.ofBijective _ ⟨braid_wind_injective p,fun g => by
    obtain ⟨b,z,h⟩ := braid_wind p g
    exact ⟨(b,z),h.symm⟩⟩

@[simp] theorem braidWindEquiv_apply (b : DiskBraids.colored p) (z : Torus.Wind (Fin p.length)) :
    braidWindEquiv p (b,z) = braid p b * wind p z := rfl

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (θ : α → kˣ)

def windingScalar : Torus.Wind (Fin p.length) →* kˣ where
  toFun z := ∏ i, (θ (p.get i)) ^ (z i).toAdd
  map_one' := by simp
  map_mul' z w := by simp only [Pi.mul_apply, toAdd_mul, zpow_add, Finset.prod_mul_distrib]

theorem windingScalar_permute (s : young p.get) (z : Torus.Wind (Fin p.length)) :
    windingScalar p θ (z ∘ s.val) = windingScalar p θ z := by
  change (∏ i, (θ (p.get i)) ^ (z (s.val i)).toAdd) =
    ∏ i, (θ (p.get i)) ^ (z i).toAdd
  apply Fintype.prod_equiv s.val
  intro i
  rw [show p.get (s.val i) = p.get i from congrFun s.property i]

theorem windingScalar_power (r : ℕ) (h : ∀ i, θ i ^ r = 1)
    (z : Torus.Wind (Fin p.length)) : windingScalar p θ z ^ r = 1 := by
  change (∏ i, (θ (p.get i)) ^ (z i).toAdd) ^ r = 1
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i _
  rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,h,one_zpow]

theorem wind_braid_move (b : DiskBraids.colored p) (z : Torus.Wind (Fin p.length)) :
    let s := (deck p).track (startPoint p.length) (braid p b)
    wind p z * braid p b = braid p b * wind p (z ∘ s.val) := by
  dsimp only
  let s := (deck p).track (startPoint p.length) (braid p b)
  have h := braid_wind_move p b (z ∘ s.val)
  change braid p b * wind p (z ∘ s.val) =
    wind p ((z ∘ s.val) ∘ s.val.symm) * braid p b at h
  have e : (z ∘ s.val) ∘ s.val.symm = z := by funext i; simp
  rw [e] at h
  exact h.symm

variable (ρ : DiskBraids.colored p →* Module.End k V)

def framedValue (g : Γ p) : Module.End k V :=
  let bz := (braidWindEquiv p).symm g
  (windingScalar p θ bz.2).val • ρ bz.1

theorem framedValue_pair (b : DiskBraids.colored p) (z : Torus.Wind (Fin p.length)) :
    framedValue p θ ρ (braid p b * wind p z) = (windingScalar p θ z).val • ρ b := by
  rw [framedValue,← braidWindEquiv_apply p b z,Equiv.symm_apply_apply]

def framedAction : Γ p →* Module.End k V where
  toFun := framedValue p θ ρ
  map_one' := by
    have e := framedValue_pair p θ ρ 1 1
    simpa using e
  map_mul' g h := by
    obtain ⟨b,z,rfl⟩ := braid_wind p g
    obtain ⟨c,w,rfl⟩ := braid_wind p h
    let s := (deck p).track (startPoint p.length) (braid p c)
    have ee : (braid p b * wind p z) * (braid p c * wind p w) =
        braid p (b*c) * wind p ((z ∘ s.val)*w) := by
      calc
        _ = (braid p b * (wind p z * braid p c)) * wind p w := by simp only [mul_assoc]
        _ = (braid p b * (braid p c * wind p (z ∘ s.val))) * wind p w :=
          congrArg (fun a => (braid p b * a) * wind p w) (wind_braid_move p c z)
        _ = _ := by rw [map_mul,map_mul]; simp only [mul_assoc]
    rw [ee,framedValue_pair,framedValue_pair,framedValue_pair,map_mul,map_mul,windingScalar_permute]
    simp only [Units.val_mul,smul_mul_assoc,mul_smul_comm,mul_smul]
    rw [smul_comm]

theorem framedAction_pair (b : DiskBraids.colored p) (z : Torus.Wind (Fin p.length)) :
    framedAction p θ ρ (braid p b * wind p z) = (windingScalar p θ z).val • ρ b :=
  framedValue_pair p θ ρ b z

@[simp] theorem framedAction_braid (b : DiskBraids.colored p) :
    framedAction p θ ρ (braid p b) = ρ b := by
  simpa only [map_one, mul_one, Units.val_one, one_smul] using
    framedAction_pair p θ ρ b 1

@[simp] theorem windingScalar_axis (i : Fin p.length) :
    windingScalar p θ (Torus.axis i) = θ (p.get i) := by
  change (∏ j, (θ (p.get j)) ^ ((Torus.axis i) j).toAdd) = θ (p.get i)
  rw [Fintype.prod_eq_single i]
  · simp [Torus.axis]
  · intro j hj
    rw [Torus.axis,Pi.mulSingle_eq_of_ne hj, toAdd_one,zpow_zero]

@[simp] theorem framedAction_mark (i : Fin p.length) :
    framedAction p θ ρ (mark p i) = (θ (p.get i)).val • (1 : Module.End k V) := by
  simpa only [map_one,one_mul,windingScalar_axis,mark] using
    framedAction_pair p θ ρ 1 (Torus.axis i)

theorem framedAction_scalar (r : ℕ) (h : ∀ i, θ i ^ r = 1) (g : Γ p) :
    ∃ (b : DiskBraids.colored p) (c : kˣ), c ^ r = 1 ∧ framedAction p θ ρ g = c.val • ρ b := by
  obtain ⟨b,z,rfl⟩ := braid_wind p g
  exact ⟨b,windingScalar p θ z,windingScalar_power p θ r h z,framedAction_pair p θ ρ b z⟩

theorem framedAction_integral (r : ℕ) (hr : 0 < r) (h : ∀ i, θ i ^ r = 1)
    (int : ∀ b, IsIntegral ℤ (ρ b)) (g : Γ p) :
    IsIntegral ℤ (framedAction p θ ρ g) := by
  obtain ⟨b,c,hc,eq⟩ := framedAction_scalar p θ ρ r h g
  have hc' : (c.val)^r = 1 := congrArg Units.val hc
  rw [eq]
  apply IsIntegral.of_pow hr
  rw [smul_pow,hc',one_smul,←map_pow]
  exact int _

end LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts
