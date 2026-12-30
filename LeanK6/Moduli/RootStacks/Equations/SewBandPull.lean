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

public import LeanK6.Moduli.RootStacks.Equations.SewFiber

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

variable {x : Frame C r R} {y : Frame D r R} {x' : Frame C' r R} {y' : Frame D' r R}
    (u : Transport (glue J x y) (glue J x' y'))


variable (φ : R →ₐ[ℂ] S)

def pull :
    Transport (glue J (x.push φ.toRingHom) (y.push φ.toRingHom))
      (glue J (x'.push φ.toRingHom) (y'.push φ.toRingHom)) :=
  (Transport.push φ u).cast (glue_push J φ.toRingHom x y) (glue_push J φ.toRingHom x' y')

theorem pull_scale (k : Index n) :
    (pull J u φ).scale k = Units.map φ.toMonoidHom (u.scale k) :=
  Transport.scale_cast _ _ _ _

theorem ratio_push (k : Index t) :
    Units.map φ.toMonoidHom (ratio (common_left J u) k) = ratio (common_left J (pull J u φ)) k := by
  have e : Units.map φ.toMonoidHom ((common_left J u).weight ht k) =
      (common_left J (pull J u φ)).weight ht k := (common_left J u).weight_push φ.toRingHom ht k
  rw [ratio,map_div,map_mul,e]
  rfl

def pushChoice (w : Choice J u) : Choice J (pull J u φ) :=
  ⟨Units.map φ.toMonoidHom w.val,by rw [← map_pow,w.property,ratio_push J u φ]⟩

def pushFiber (p : Fiber J u) : Fiber J (pull J u φ) where
  val := (Transport.push φ p.val.1,Transport.push φ p.val.2)
  property := (map_push J φ p.val.1 p.val.2).symm.trans
    (congrArg (fun v => pull J v φ) p.property)

theorem select_push (p : Fiber J u) :
    select J (pull J u φ) (pushFiber J u φ p) = pushChoice J u φ (select J u p) := rfl

theorem fill_push (w : Choice J u) :
    fill J (pull J u φ) (pushChoice J u φ w) = pushFiber J u φ (fill J u w) := by
  apply (splitFiber J (pull J u φ)).injective
  change select J _ _ = select J _ _
  rw [select_fill,select_push,select_fill]

variable {A : Type} [CommRing A] [Algebra ℂ A]
theorem pull_comp (ψ : S →ₐ[ℂ] A) :
    pull J (pull J u φ) ψ = pull J u (ψ.comp φ) := by
  apply Transport.ext
  intro k
  rw [pull_scale,pull_scale,pull_scale]
  exact Units.ext rfl

end Band

end Sew

end LeanK6.Divisibility.RootAlgebra
end
