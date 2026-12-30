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

public import LeanK6.Moduli.RootStacks.Equations.SewBandPull

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset
namespace Sew
variable {m t s n a r : ℕ}
variable {C C' : Tree t} {D D' : Tree s} {G : Tree n} {J : Join t s n a}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

open Grafted
variable {G' : Tree n} {T T' : Tree m}


namespace Band
variable (J : Join t s n a)


variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)


open LeanK6.Divisibility.RootAlgebra.Frame

variable (x : Frame C r R) (y : Frame D r R)

abbrev Kernel := Fiber J (Transport.id (glue J x y))

def neutral : Choice J (Transport.id (glue J x y)) :=
  ⟨1,ratio_eq (Transport.id x) (left J)⟩

def kernel : rootsOfUnity r R ≃ Kernel J x y :=
  sheet J _ (neutral J x y)

theorem kernel_left (ζ : rootsOfUnity r R) (i : Index t) :
    (kernel J x y ζ).val.1.scale i = if i = left J then ζ.val else 1 := by
  change (if i = left J then ζ.val * 1 else (1 : Rˣ)) = _
  rw [mul_one]

theorem kernel_right (ζ : rootsOfUnity r R) (j : Index s) :
    (kernel J x y ζ).val.2.scale j = if j = right s then ζ.val⁻¹ else 1 := by
  change (if j = right s then (ζ.val * 1)⁻¹ * 1 else (1 : Rˣ)) = _
  rw [mul_one,mul_one]

theorem kernel_mul (ζ η : rootsOfUnity r R) :
    (kernel J x y (ζ * η)).val =
      (((kernel J x y ζ).val.1.join (kernel J x y η).val.1),
        (kernel J x y ζ).val.2.join (kernel J x y η).val.2) := by
  apply Prod.ext
  · apply Transport.ext
    intro i
    change _ = (kernel J x y ζ).val.1.scale i * (kernel J x y η).val.1.scale i
    rw [kernel_left,kernel_left,kernel_left]
    split <;> simp
  · apply Transport.ext
    intro j
    change _ = (kernel J x y ζ).val.2.scale j * (kernel J x y η).val.2.scale j
    rw [kernel_right,kernel_right,kernel_right]
    split <;> simp [mul_comm]

def changeRoot (φ : R →ₐ[ℂ] S) (ζ : rootsOfUnity r R) : rootsOfUnity r S :=
  ⟨Units.map φ.toMonoidHom ζ.val,(mem_rootsOfUnity _ _).mpr
    (by rw [← map_pow,(mem_rootsOfUnity _ _).mp ζ.property,map_one])⟩

theorem kernel_push (φ : R →ₐ[ℂ] S) (ζ : rootsOfUnity r R) :
    (kernel J (x.push φ.toRingHom) (y.push φ.toRingHom) (changeRoot φ ζ)).val =
      (Transport.push φ (kernel J x y ζ).val.1, Transport.push φ (kernel J x y ζ).val.2) := by
  apply Prod.ext
  · apply Transport.ext
    intro i
    change _ = Units.map φ.toMonoidHom ((kernel J x y ζ).val.1.scale i)
    rw [kernel_left,kernel_left]
    split <;> first | rfl | exact (map_one _).symm
  · apply Transport.ext
    intro j
    change _ = Units.map φ.toMonoidHom ((kernel J x y ζ).val.2.scale j)
    rw [kernel_right,kernel_right]
    split
    · rw [map_inv]; rfl
    exact (map_one _).symm

end Band

end Sew

end LeanK6.Divisibility.RootAlgebra
end
