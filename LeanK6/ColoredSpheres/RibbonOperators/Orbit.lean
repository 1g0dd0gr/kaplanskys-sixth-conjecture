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

public import LeanK6.ColoredSpheres.RibbonOperators.Tails
public import LeanK6.Rigidity.PeriodMaps.FreeBound

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Growth forces a nonzero right relation -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
namespace Tails
open LeanK6.PeriodMaps.InvariantIntegral
variable {A : Type*} [Ring A] [Algebra k A]

variable (ρ : J →ₐ[k] Module.End k A) (δ : A →ₐ[k] A) (W : Submodule k A)

def orbit (x : A) : Submodule k A := LinearMap.range (ρ.toLinearMap.flip x)

theorem orbit_mem (g : J) (x : A) : ρ g x ∈ orbit ρ x := ⟨g,rfl⟩

theorem orbit_self (x : A) : x ∈ orbit ρ x := by
  simpa only [map_one,one_apply_eq_self] using orbit_mem ρ 1 x

theorem orbit_stable (x : A) : Stable ρ (orbit ρ x) := by
  rintro h _ ⟨g,rfl⟩
  refine ⟨h * g,?_⟩
  change ρ (h*g) x = ρ h (ρ g x)
  rw [map_mul]; rfl

theorem orbit_span {D : Type*} [Fintype D] (b : Basis D k J) (x : A) :
    Submodule.span k (Set.range (fun i => ρ (b i) x)) = orbit ρ x := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i,rfl⟩
    exact orbit_mem ρ _ _
  · rintro _ ⟨g,rfl⟩
    rw [← b.sum_repr g,map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

variable {ρ δ W} {T : Crossing k J}

theorem orbit_good (G : Generated ρ δ W) {n : ℕ} {x : A} (hx : x ∈ W ^ n) :
    Good ρ δ (orbit ρ x * ⊤) := by
  constructor
  · exact (orbit_stable ρ x).mul (fun _ _ _ => Submodule.mem_top) G.compat
  · intro y hy
    suffices h : orbit ρ x * ⊤ ≤ (orbit ρ x * ⊤).comap δ.toLinearMap from h hy
    rw [Submodule.mul_le]
    rintro _ ⟨g,rfl⟩ z _
    change δ (ρ g x * z) ∈ orbit ρ x * ⊤
    rw [map_mul,G.commute,G.power n x hx,map_smul]
    exact Submodule.mul_mem_mul ((orbit ρ x).smul_mem _ (orbit_mem ρ _ _)) Submodule.mem_top
  · intro y hy z
    have h := Submodule.mul_mem_mul hy (show z ∈ (⊤ : Submodule k A) from Submodule.mem_top)
    rw [mul_assoc] at h
    exact mul_right_mono (a := orbit ρ x) le_top h

/-- The coefficients of the braid on the row space are independent
of the two column labels. They come from the same universal crossing,
in the multiplication formula for the braided commutative algebra. -/
theorem orbit_exchange {D : Type*} [Fintype D] (b : Basis D k J)
    {I : Type*} (x : I → A) (hb : Channel.Braided ρ T) :
    Orbit.Exchanges k (fun i j => ρ (b j) (x i)) := by
  let F (g h : J) : I × I → A := fun z => ρ g (x z.2) * ρ h (x z.1)
  let M := Submodule.span k (Set.range (fun v : D × D => F (b v.1) (b v.2)))
  have expand (g : J) (a : A) : ρ g a = ∑ i, b.repr g i • ρ (b i) a := by
    have h := congrArg (fun z => ρ z a) (b.sum_repr g)
    simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] using h.symm
  have mem (g h : J) : F g h ∈ M := by
    have eq : F g h = ∑ i, ∑ j,
        (b.repr g i * b.repr h j) • F (b i) (b j) := by
      ext z
      unfold F
      rw [expand g, expand h, Finset.sum_mul_sum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_mul_smul_comm]
    rw [eq]
    exact M.sum_mem fun i _ => M.sum_mem fun j _ => M.smul_mem _
      (Submodule.subset_span ⟨(i, j), rfl⟩)
  intro a c
  have eq : (fun z : I × I => ρ (b a) (x z.1) * ρ (b c) (x z.2)) =
      ∑ i, F (T.r i * b c) (T.l i * b a) := by
    ext z
    rw [hb _ _]
    simp only [Finset.sum_apply, F, map_mul, mul_apply_eq_comp,
      LinearMap.comp_apply]
  rw [eq]
  exact M.sum_mem fun i _ => mem _ _

theorem independent_bound [CharZero k] [Nontrivial A] {D : Type*} [Fintype D] (b : Basis D k J)
    {n : ℕ} (x : Fin n → A) (hb : Channel.Braided ρ T)
    (h : ∀ c : Fin n → A, (∀ g, ∑ i, ρ g (x i) * c i = 0) → c = 0) :
    n ≤ Fintype.card D := by
  classical
  rw [← Fintype.card_fin n]
  apply Orbit.free_module_bound _ (orbit_exchange b x hb)
  · rw [← LinearMap.ker_eq_bot,eq_bot_iff]
    intro c hc
    have hc' : ∀ j, ∑ i, ρ (b j) (x i) * c i = 0 :=
      fun j => congrFun (LinearMap.mem_ker.mp hc) j
    let f : J →ₗ[k] A := ∑ i, (LinearMap.mulRight k (c i)).comp (ρ.toLinearMap.flip (x i))
    have hf (g : J) : f g = ∑ i, ρ g (x i) * c i := by
      simp only [f,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.mulRight_apply,
        LinearMap.flip_apply,AlgHom.toLinearMap_apply]
    have hz : f = 0 := b.ext fun j => (hf _).trans (hc' j)
    exact h c fun g => by rw [← hf,hz,LinearMap.zero_apply]

end Tails
end LeanK6.ColoredSpheres.Braid

