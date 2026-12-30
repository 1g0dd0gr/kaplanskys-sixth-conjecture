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

public import LeanK6.Moduli.RootStacks.Rotations.TurnMeasure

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

variable {C D : Tree 3} [NeZero r] {x y : Stable 3 r} {p q : ArrayAt 3 ℂˣ}
local notation "h₃" => (by decide : 2 ≤ 3)
local instance : Fact (2 ≤ 3) := ⟨h₃⟩
variable [Algebra ℂ R] [Algebra ℂ S]

def adjust (z : Coarse C R) : Index 3 → Rˣ := correction C (signs R) (ticks z)

theorem adjust_map (f : R →+* S) (z : Coarse C R) (k : Index 3) :
    Units.map f.toMonoidHom (adjust z k) = adjust (z.push f) k := by
  rw [adjust,correction_map,signs_map,ticks_map];rfl

def adjustRoot (h : x ∈ C.vicinity) : Index 3 → ℂˣ :=
  correction C (orientation r) (ratios h)

theorem adjust_eq (h : x ∈ C.vicinity) (u : Adapted C x p) (k : Index 3) :
    adjustRoot h k = correction C (orientation r) p k :=
  correction_eq _ (uniform_div (ratios_adapted h) u) _

theorem adjust_power (h : x ∈ C.vicinity) (z : Coarse C ℂ) (e : forget x = z.curve)
    (k : Index 3) : adjustRoot h k ^ r = adjust z k := by
  rw [adjustRoot,adjust,← powMonoidHom_apply,correction_map]
  simp only [powMonoidHom_apply,orientation_power,ratios_power h z e]

theorem node_adjust (h : x ∈ C.vicinity) (u : Adapted C x p)
    (V : (flipTree C).Node) :
    (↑(nodeValue (rotateArray (orientation r) p) V / nodeValue p (unflipNode V)) : ℂ) *
       (axis (unflipNode V)).low.quotientRoot (axis (unflipNode V)).high x =
          (axis V).low.quotientRoot (axis V).high (mirror x) := by
  have l := same_everywhere (same_low V) (mem_locus.mpr h)
  have d := same_everywhere (same_high V).symm (mem_locus.mpr h)
  have a := (axis (unflipNode V)).nested (mem_locus.mpr h)
  rw [nodeValue,nodeValue,rotate_edge,rotate_edge,mul_div_mul_comm,div_div_div_cancel_right,
    mul_div_assoc,div_div_div_comm (atDist p _),div_eq_mul_inv (atDist p _ / _),inv_div,
    Units.val_mul,Units.val_mul,u (same_low V),u (same_high V).symm,mul_assoc,
    mul_right_comm,Distance.chain l.le a,Distance.chain (l.le.trans a) d.le,
    quotient_rev ((l.le.trans a).trans d.le)]

theorem adjusts (h : x ∈ C.vicinity) (k : Index 3) :
    (adjustRoot h k : ℂ) * localRoot C x (pick k) =
      localRoot (flipTree C) (mirror x) k := by
  rcases k with i|P
  · exact mul_zero _
  by_cases b : P.val ∈ (flipTree C).vertices
  · let V := P.strand b
    rw [adjustRoot,correction,pick,section_node h (V:=unflipNode V) rfl,
      section_node (vicinity h) (V:=V) rfl,signal_node (V:=V) _ rfl,
      signal_node (V:=unflipNode V) _ rfl]
    exact node_adjust h (ratios_adapted h) V
  have d : (revCut P).val ∉ C.vertices := mt (unflip_vertex _).mpr b
  rw [adjustRoot,correction,pick,signal,signal,dite_eq_right b,dite_eq_right d,div_one,
    section_off x d,section_off (mirror x) b,Units.val_one,mul_one]


theorem adjust_one (z : Coarse C ℂ) {v : Stable 3 1} (e : forget v = z.curve) :
    adjustRoot (mem_locus.mp (e.symm ▸ z.curve_mem)) = adjust z :=
  funext fun k => (pow_one _).symm.trans (adjust_power _ z e k)

theorem adjust_value (z : Coarse C ℂ) (k : Index 3) :
    (adjust z k : ℂ) * z.sectionAt (pick k) = (flipBase z).sectionAt k := by
  obtain ⟨v,e⟩ := forget_surjective 1 z.curve
  have h : v ∈ C.vicinity := mem_locus.mp (e.symm ▸ z.curve_mem)
  have w : forget (mirror v) = (flipBase z).curve := by rw [mirror_base,e,flip_complex]
  have a := adjusts h k
  rwa [local_one w,local_one e,adjust_one z e] at a

theorem adjust_val_map (f : R →+* S) (z : Coarse C R) (k : Index 3) :
    f (adjust z k) = (adjust (z.push f) k : S) := congrArg Units.val (adjust_map f z k)

theorem adjust_section (z : Coarse C R) (k : Index 3) :
    (adjust z k : R) * z.sectionAt (pick k) = (flipBase z).sectionAt k := by
  obtain ⟨A,_,_,d,u,f,rfl⟩ := z.generic
  have e : (adjust u k : A) * u.sectionAt (pick k) = (flipBase u).sectionAt k := by
    apply d.equal
    intro g
    rw [map_mul,adjust_val_map,← Coarse.section_push,← Coarse.section_push,flip_map,adjust_value]
  rw [← flip_map,Coarse.section_push,Coarse.section_push,← e,map_mul,adjust_val_map]

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
