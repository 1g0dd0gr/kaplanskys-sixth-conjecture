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

public import LeanK6.Moduli.RootStacks.Equations.Transport
public import LeanK6.Moduli.RootStacks.Equations.SewWeight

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

open LeanK6.Divisibility.RootAlgebra.Frame

variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)


variable (J : Join t s n a)

def glue (x : Frame C r R) (y : Frame D r R) : Frame (whole J C D) r R where
  base := weld (grafted J C D) x.base y.base
  coeff k := ((line J k).corr (grafted J C D)).val x.base y.base *
    (line J k).role.eval x.coeff y.coeff
  sectionVal k := (line J k).role.eval x.sectionVal y.sectionVal
  power k := by
    rw [Units.val_mul,Role.val,Role.pow,mul_assoc,Role.mul,
      funext x.power,funext y.power,(line J k).section_ring]
  mark i := (line J _).mark x.sectionVal y.sectionVal x.mark y.mark i rfl

theorem glue_push (φ : R →+* S) (x : Frame C r R) (y : Frame D r R) :
    (glue J x y).push φ = glue J (x.push φ) (y.push φ) := by
  refine Frame.ext (weld_map _ _ _ _) ?_ ?_
  · funext k
    dsimp only [glue,Frame.push]
    rw [map_mul,GluingFactor.natural,Role.map]
    rfl
  · exact funext fun k => (line J k).role.map φ.toMonoidHom x.sectionVal y.sectionVal

variable {C'' : Tree t} {D'' : Tree s}
variable {x : Frame C r R} {y : Frame D r R} {x' : Frame C' r R} {y' : Frame D' r R}
variable {x'' : Frame C'' r R} {y'' : Frame D'' r R}

def map (f : Transport x x') (g : Transport y y') : Transport (glue J x y) (glue J x' y') where
  base := weld_common (grafted J C D) (grafted J C' D') f.base g.base
  scale k := (line J k).role.eval f.scale g.scale
  linear k := by
    change (_ * (line J k).role.eval x.coeff y.coeff) * _ =
      (weld_common (grafted J C D) (grafted J C' D') f.base g.base).weight hn k *
        (_ * (line J k).role.eval x'.coeff y'.coeff)
    rw [Role.pow,mul_assoc,Role.mul,funext f.linear,funext g.linear,← Role.mul,
      ← mul_assoc,← (line J k).weight (grafted J C D) (grafted J C' D'),mul_assoc]
  sections k := by
    dsimp only [glue]
    rw [Role.val,Role.mul,funext f.sections,funext g.sections]

theorem map_id (x : Frame C r R) (y : Frame D r R) :
    map J (Transport.id x) (Transport.id y) = Transport.id (glue J x y) :=
  Transport.ext fun k => (line J k).role.one

theorem map_join (f : Transport x x') (g : Transport y y')
    (f' : Transport x' x'') (g' : Transport y' y'') :
    map J (f.join f') (g.join g') = (map J f g).join (map J f' g') :=
  Transport.ext fun k => ((line J k).role.mul f.scale f'.scale g.scale g'.scale).symm

theorem map_push_scale (φ : R →ₐ[ℂ] S) (f : Transport x x') (g : Transport y y') (k : Index n) :
    (Transport.push φ (map J f g)).scale k =
      (map J (Transport.push φ f) (Transport.push φ g)).scale k :=
  (line J k).role.map (Units.map φ.toMonoidHom) f.scale g.scale

theorem map_push (φ : R →ₐ[ℂ] S) (f : Transport x x') (g : Transport y y') :
    (Transport.push φ (map J f g)).cast (glue_push J φ.toRingHom x y) (glue_push J φ.toRingHom x' y') =
      map J (Transport.push φ f) (Transport.push φ g) :=
  Transport.ext fun k => (Transport.scale_cast _ _ _ _).trans (map_push_scale J φ f g k)

end Sew

end LeanK6.Divisibility.RootAlgebra
end
