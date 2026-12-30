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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionRestriction

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered

namespace Contraction

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {m : ℕ}

namespace Patch

variable {P : Patch m R} {Q : Patch m S} {f : R →+* S}
  {a : P.Needle} {b : Q.Needle}

namespace Restriction

variable {F : Restriction P Q f a b}

theorem compatible.eval (h : F.compatible)
    (x : P.FunctionPair) (y : Q.FunctionPair) (ha : x.toPole = a) (hb : y.toPole = b)
    (hz : y.z = F.outside x.z)
    (hn : F.near y.n = F.scale.val * F.oldU x.n)
    (gn : F.away y.n = F.away b.t * F.oldV x.z) :
    (y.eval Q.point).Agree ((x.eval P.point).push f) := by
  have hta : x.t = a.t := congrArg Pole.t ha
  have htb : y.t = b.t := congrArg Pole.t hb
  unfold compatible at h
  cases hQ : Q.point <;> cases hP : P.point <;> rw [hP,hQ] at h
  · rename_i j i
    obtain ⟨k,kj,ki⟩ := h
    change j y.n * f (i x.t) = f (i x.n) * j y.t
    rw [hta,htb,← kj,← kj,hn,F.parameter,map_mul,map_mul,ki,ki]
    ring
  · rename_i j i
    obtain ⟨k,kj,ki⟩ := h
    change j y.n * f 1 = f (i x.z) * j y.t
    rw [map_one,mul_one,htb,← kj,← kj,gn,map_mul,ki,mul_comm]
  · rename_i j i
    obtain ⟨k,kj,ki⟩ := h
    change j y.z * f (i x.t) = f (i x.n) * 1
    rw [hz,mul_one,← ki x.n,x.glue,map_mul,kj,ki,mul_comm]
  · rename_i j i
    change j y.z * f 1 = f (i x.z) * 1
    rw [hz,map_one,h x.z]

theorem compatible.transfer (h : F.compatible) (x : P.FunctionPair) (ha : x.toPole = a) :
    ∃ y : Q.FunctionPair, y.toPole = b ∧
      (∀ i, Q.marks i y.z = f (P.marks i x.z)) ∧
      (y.eval Q.point).Agree ((x.eval P.point).push f) := by
  obtain ⟨y,hb,hz,hn,gn⟩ := F.extend x ha
  exact ⟨y,hb,fun i => by rw [hz,F.marked],h.eval x y ha hb hz hn gn⟩

end Restriction

end Patch

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
