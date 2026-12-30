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

public import LeanK6.Moduli.RootStacks.Rotations.TurnTree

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

section
variable {i j k : Fin m}

def sample (x : Coarse T R) (d : i ≠ j) (b : k ∈ (flipTree T).join i j) : R :=
  (Formula.read (t:=1) _ _ _ (fun z _ => z.curve_mem i.rev j.rev (Fin.rev_injective.ne d)
    ((mem_rev k _).mp ((flip_join d) ▸ b)))).val x isUnit_one

theorem sample_map (f : R →+* S) (x : Coarse T R) (d : i ≠ j)
    (b : k ∈ (flipTree T).join i j) : f (sample x d b) = sample (x.push f) d b :=
  Formula.map _ f _ _

theorem sample_complex (x : Coarse T ℂ) (d : i ≠ j)
    (b : k ∈ (flipTree T).join i j) : sample x d b = value ((base x.curve).coords i k j) := by
  rw [coords_base]
  exact Formula.read_complex _ _ _ _ _ _

end

def shape (x : Coarse T R) (z : (flipTree T).Free) : R :=
  sample x (anchors z.1).ne (k:=z.2.val) (by
    rw [(anchors z.1).join_eq];exact z.2.property.1.1)

def normal (x : Coarse T R) (V : (flipTree T).Node) : R :=
  sample x (axis V).above.ne (k:=(axis V).j) (by
    rw [(axis V).above.join_eq];exact ((flipTree T).parent_above V).1 (axis V).below.right)

theorem shape_map (f : R →+* S) (x : Coarse T R) :
    f ∘ shape x = shape (x.push f) := funext fun _ => sample_map f x _ _

theorem normal_map (f : R →+* S) (x : Coarse T R) :
    f ∘ normal x = normal (x.push f) := funext fun _ => sample_map f x _ _

theorem shape_complex (x : Coarse T ℂ) :
    shape x = ((flipTree T).recover (base x.curve)).1 :=
  funext fun _ => sample_complex x _ _

theorem normal_complex (x : Coarse T ℂ) :
    normal x = (flipTree T).normals (base x.curve) :=
  funext fun _ => sample_complex x _ _

theorem admissible (x : Coarse T R) : IsUnit (denominator (shape x) (normal x)) := by
  obtain ⟨A,_,_,d,u,f,rfl⟩ := x.generic
  rw [← shape_map,← normal_map,← denominator_map]
  apply IsUnit.map
  apply d.unit
  intro g
  rw [denominator_map,shape_map,normal_map,shape_complex,normal_complex]
  exact (Coarse.fromCurve _ (flip_locus (u.push g).curve_mem)).admissible

def flipBase (x : Coarse T R) : Coarse (flipTree T) R := ⟨shape x,normal x,admissible x⟩

theorem flip_map (f : R →+* S) (x : Coarse T R) :
    (flipBase x).push f = flipBase (x.push f) :=
  Coarse.ext (shape_map f x) (normal_map f x)

theorem flip_complex (x : Coarse T ℂ) : (flipBase x).curve = base x.curve := by
  have e : flipBase x = Coarse.fromCurve _ (flip_locus x.curve_mem) :=
    Coarse.ext (shape_complex x) (normal_complex x)
  rw [e,Coarse.curve_fromCurve]

theorem flip_common {x : Coarse T R} {y : Coarse U R} (h : x.Common y) :
    (flipBase x).Common (flipBase y) := by
  obtain ⟨A,_,_,d,u,v,w,z,a,_,f,rfl,_,rfl,_⟩ := generic_common h h
  rw [← flip_map,← flip_map]
  apply Coarse.Common.push
  apply detected_common d
  intro g
  rw [flip_map,flip_map,Coarse.Common.complex,flip_complex,flip_complex,Coarse.Common.complex.mp (a.push g)]

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
