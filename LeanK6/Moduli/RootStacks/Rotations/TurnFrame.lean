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

public import LeanK6.Moduli.RootStacks.Rotations.TurnLinear

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Turning
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter
open Refinement

variable {m r : ℕ} {T U : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]
variable {M N : Type} [CommGroup M] [CommGroup N]

variable [Algebra ℂ R] [Algebra ℂ S]
variable {C D E : Tree 3}
local notation "h₃" => (by decide : 2 ≤ 3)
local instance : Fact (2 ≤ 3) := ⟨h₃⟩
open LeanK6.Divisibility.RootAlgebra.Frame

def turn (x : Frame C r R) : Frame (flipTree C) r R where
  base := flipBase x.base
  coeff k := adjust x.base k * x.coeff (pick k)
  sectionVal k := x.sectionVal (pick k)
  power k := by rw [Units.val_mul,mul_assoc,x.power,adjust_section]
  mark i := x.mark (cycle i)

theorem turn_push (φ : R →+* S) (x : Frame C r R) :
    (turn x).push φ = turn (x.push φ) := by
  refine Frame.ext (flip_map _ _) ?_ rfl
  funext k
  dsimp only [turn,Frame.push]
  rw [map_mul,adjust_map]

variable {x : Frame C r R} {y : Frame D r R} {z : Frame E r R}

def send (f : Transport x y) : Transport (turn x) (turn y) where
  base := flip_common f.base
  scale k := f.scale (pick k)
  linear k := by
    change (adjust _ k * x.coeff (pick k)) * _ = (flip_common f.base).weight h₃ k *
      (adjust _ k * y.coeff (pick k))
    rw [mul_assoc,f.linear,← mul_assoc,← weight,mul_assoc]
  sections k := f.sections (pick k)

theorem send_id (x : Frame C r R) : send (Transport.id x) = Transport.id (turn x) :=
  Transport.ext fun _ => rfl

theorem send_join (f : Transport x y) (g : Transport y z) :
    send (f.join g) = (send f).join (send g) := Transport.ext fun _ => rfl

theorem send_push (φ : R →ₐ[ℂ] S) (f : Transport x y) :
    (Transport.push φ (send f)).cast (turn_push φ.toRingHom x) (turn_push φ.toRingHom y) =
      send (Transport.push φ f) := Transport.ext fun _ => Transport.scale_cast _ _ _ _

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
