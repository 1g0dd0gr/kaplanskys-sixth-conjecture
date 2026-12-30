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

public import LeanK6.SphereIntegrality.Arithmetic.Closed
public import LeanK6.SphereIntegrality.Arithmetic.Local

@[expose] public section

section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
A finite-order character isolates one stalk in the boundary terms of the curve trace
formula. The characteristic polynomials at interior closed points and the two trace
formulas then force equality at that stalk.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
namespace ClosedPointPolynomials
open Module Polynomial
variable {Δ V : Type*} [Group Δ] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (places : Set Δ) (ρ θ : Δ →* End ℂ V)

def Over (g : Δ) := ∃ x ∈ places, ∃ n : ℕ, x^n = g

def Match : Prop := ∀ x ∈ places, (ρ x).charpoly = (θ x).charpoly

theorem Match.over (h : Match places ρ θ) (g : Δ) (e : Over places g) :
    character ρ g = character θ g ∧ character ρ g⁻¹ = character θ g⁻¹ := by
  obtain ⟨x,hx,n,rfl⟩ := e
  exact extension_pair ρ θ x (h x hx) n

structure Probe (Δ : Type*) [Group Δ] (places : Set Δ) where
  points : ℕ → ℕ
  atPoint : ∀ n, Fin (points n) → Δ
  over : ∀ n, 0 < n → ∀ i, Over places (atPoint n i)
  twist : ∀ n, Fin (points n) → ℂ

namespace Probe
open Curve
variable {places} (P : Probe Δ places)

def counts (n : ℕ) := ∑ i, P.twist n i * character ρ (P.atPoint n i)

structure TraceFormula (u f : Δ) {d : ℕ} (e : u*f = f*u^d) where
  spectrum : Spectrum (finrank ℂ V) Unit
  fixed : spectrum.fixed = 0
  trace : ∀ n, 0 < n → spectrum.evaluate (fun z => z^n) = P.counts ρ n
  roots : spectrum.roots = (stalk ρ u f e).charpoly.roots
  pureIfFull : ρ u = 1 → spectrum.Full

theorem local_factor (h : Match places ρ θ) (u f : Δ) {d : ℕ} (e : u*f = f*u^d)
    (a : ρ u = 1) (A : P.TraceFormula ρ u f e) (B : P.TraceFormula θ u f e) :
    (stalk ρ u f e).charpoly = (stalk θ u f e).charpoly := by
  have H : A.spectrum.Same B.spectrum := by
    intro n hn
    rw [A.trace n hn,B.trace n hn,counts,counts]
    exact Finset.sum_congr rfl (fun i _ =>
      congrArg (P.twist n i * ·) (h.over _ ρ θ _ (P.over n hn i)).1)
  have r := Spectrum.local_roots _ _ H (A.pureIfFull a) A.fixed B.fixed
  rw [A.roots,B.roots] at r
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (stalk ρ u f e).charpoly_monic,
    (IsAlgClosed.splits _).eq_prod_roots_of_monic (stalk θ u f e).charpoly_monic,r]

end Probe
end ClosedPointPolynomials
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
end

section
/-! # All conjugates and powers of Frobenius elements -/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
open Module
variable {G : Type*} [Group G] (P : Set G)
namespace Bridge

def tested : Set G := {x | ∃ y ∈ P, ∃ n : ℕ, ∃ z : G, MulAut.conj z (y^n) = x}

theorem included : P ⊆ tested P := fun x hx => ⟨x,hx,1,1,by simp⟩

theorem powers {x : G} (hx : x ∈ tested P) (d : ℕ) : x^d ∈ tested P := by
  obtain ⟨y,hy,n,z,rfl⟩ := hx
  exact ⟨y,hy,n*d,z,by rw [pow_mul,map_pow]⟩

end Bridge

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ θ : G →* End ℂ V)

theorem ClosedPointPolynomials.Match.tested (h : ClosedPointPolynomials.Match P ρ θ) :
    ∀ x ∈ Bridge.tested P, character ρ x = character θ x := by
  have inv (R : G →* End ℂ V) (a g : G) : character R (MulAut.conj g a) = character R a := by
    change LinearMap.trace ℂ V (R (g*a*g⁻¹)) = LinearMap.trace ℂ V (R a)
    rw [map_mul,LinearMap.trace_mul_comm,← map_mul,inv_mul_cancel_left]
  rintro _ ⟨y,hy,n,g,rfl⟩
  rw [inv,inv]
  exact (ClosedPointPolynomials.extension_pair ρ θ y (h y hy) n).1

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
end
