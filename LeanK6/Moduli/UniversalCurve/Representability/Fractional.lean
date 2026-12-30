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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionChange

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


namespace FractionalLinear
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable (M : Contraction.Change R) (f : R →+* S) (g : S →+* T)

def adj : Contraction.Change R :=
  ⟨M.d,-M.b,-M.c,M.a,by simpa only [neg_mul_neg,mul_comm M.d M.a] using M.det⟩

theorem adj_push : (adj M).push f = adj (M.push f) := by
  simp only [adj,Contraction.Change.push,map_neg]

def act : PLine R → PLine R :=
  Quotient.map M.act (fun _ _ h => M.congr h)

theorem act_mk (p : Homogeneous R) : act M (PLine.mk p) = PLine.mk (M.act p) := rfl

theorem act_map (z : PLine R) : PLine.map f (act M z) = act (M.push f) (PLine.map f z) := by
  obtain ⟨p,rfl⟩ := Quotient.exists_rep z
  exact congrArg PLine.mk (M.push_act f p)

theorem left (z : PLine R) : act (adj M) (act M z) = z := by
  obtain ⟨p,rfl⟩ := Quotient.exists_rep z
  apply PLine.eq.mpr
  dsimp only [Contraction.Change.act,adj,Homogeneous.Agree]
  ring

theorem right (z : PLine R) : act M (act (adj M) z) = z := by
  obtain ⟨p,rfl⟩ := Quotient.exists_rep z
  apply PLine.eq.mpr
  dsimp only [Contraction.Change.act,adj,Homogeneous.Agree]
  ring

def equiv : PLine R ≃ PLine R := ⟨act M,act (adj M),left M,right M⟩

theorem affine {x y : R} : act M (PLine.affine x) = PLine.affine y ↔
    M.a * x + M.b = y * (M.c * x + M.d) := by
  rw [PLine.affine,PLine.affine,act_mk,PLine.eq,Homogeneous.agree_affine]
  simp only [Contraction.Change.act,Homogeneous.affine,mul_one]

theorem infinity {y : R} : act M PLine.infinity = PLine.affine y ↔ M.a = y * M.c := by
  rw [PLine.infinity,PLine.affine,act_mk,PLine.eq,Homogeneous.agree_affine]
  simp only [Contraction.Change.act,Homogeneous.infinity,mul_one,mul_zero,add_zero]

theorem fixed : act M PLine.infinity = PLine.infinity ↔ M.c = 0 := by
  rw [PLine.infinity,act_mk,PLine.eq,Homogeneous.agree_infinity]
  simp only [Contraction.Change.act,Homogeneous.infinity,mul_one,mul_zero,add_zero]

end FractionalLinear

end LeanK6.Divisibility.RootAlgebra.Ratios
end
