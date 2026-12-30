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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchComplex
public import LeanK6.Moduli.RootStacks.Equations.SewGlue

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

open Algebraic RootAlgebra

namespace Clutching
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open LeanK6.PeriodMaps.Spheres
variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
  (J : Join t s n a)

def assemble (x : Local t r S) (y : Local s r S) : Framed n r S :=
  ⟨_,Sew.glue J (read x).frame (read y).frame⟩

def assembleMap {x x' : Local t r S} {y y' : Local s r S} (p : x ⟶ x') (q : y ⟶ y') :
    assemble J x y ⟶ assemble J x' y' :=
  Sew.map J (frameHom x x' p) (frameHom y y' q)

theorem assemble_pull (f : T ⟶ S) (x : Local t r S) (y : Local s r S) :
    (assemble J x y).pull f = assemble J (x.pull f) (y.pull f) := by
  change Framed.mk (S:=T) _ ((Sew.glue J (read x).frame (read y).frame).push _) =
    Framed.mk (S:=T) _ (Sew.glue J (read (x.pull f)).frame (read (y.pull f)).frame)
  rw [Sew.glue_push,read_pull,read_pull,Slice.frame_push,Slice.frame_push]
  rfl

def rule (r : ℕ) [NeZero r] : Rule (roots t r) (roots s r) n r where
  obj := assemble J
  map p q := assembleMap J p q
  map_id x y := Sew.map_id J (read x).frame (read y).frame
  map_comp p q p' q' := Sew.map_join J (frameHom _ _ p) (frameHom _ _ q)
    (frameHom _ _ p') (frameHom _ _ q')
  pull := assemble_pull J
  natural {_ _} f {_ _ _ _} p q := by
    apply Framed.hom_ext
    intro k
    simp only [Framed.scale_comp,Framed.scale_eqToHom,mul_one,one_mul]
    exact Sew.map_push_scale J f.unop.hom (frameHom _ _ p) (frameHom _ _ q) k

end Clutching

end LeanK6.Divisibility.RootComparison.Etale
end
