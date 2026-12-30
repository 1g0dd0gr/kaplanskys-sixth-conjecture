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

public import LeanK6.Moduli.RootStacks.Equations.Overlaps

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
variable {m r : ℕ} {T : Tree m}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

abbrev Port (U : Tree m) := Option (Fin m) ⊕ U.Node

def port (U : Tree m) : Port U → Index m := Sum.elim Sum.inl (fun V => .inr (Tree.cut V))

variable {U V : Tree m}

namespace Slice

variable [NeZero r]

omit [Algebra ℂ R] in
theorem power_section (x : Slice T r R) (k : Index m) : x.sectionVal k ^ r = x.base.sectionAt k :=
  (one_mul _).symm.trans (x.frame.power k)

variable [Fact (2 ≤ m)]

structure Out (x : Slice T r R) (U : Tree m) where
  target : Slice U r R
  arrow : Arrow x target

structure Choices (x : Slice T r R) (U : Tree m) where
  meets : x.base.Meets U
  root : Port U → Rˣ
  power : ∀ i, root i ^ r = x.base.link Fact.out meets (port U i)

namespace Choices

variable {x : Slice T r R} (v : Choices x U)

omit [NeZero r] in
@[ext] theorem ext {v w : Choices x U} (e : ∀ i, v.root i = w.root i) : v = w := by
  cases v; cases w; congr; exact funext e

def base (v : Choices x U) : Coarse U R := x.base.move U v.meets

theorem source_power (v : Choices x U) (k : Index m) :
    x.sectionVal k ^ r = (x.base.link Fact.out v.meets k : R) * v.base.sectionAt k :=
  (x.power_section k).trans (x.base.link_section Fact.out v.meets k).symm

theorem off_power (D : Cut m) (h : D.val ∉ U.vertices) :
    x.sectionVal (.inr D) ^ r = (x.base.link Fact.out v.meets (.inr D) : R) := by
  rw [v.source_power,v.base.section_outside _ h,mul_one]

theorem off_unit (v : Choices x U) (D : Cut m) (h : D.val ∉ U.vertices) :
    IsUnit (x.sectionVal (.inr D)) := by
  rw [← isUnit_pow_iff (NeZero.ne r),v.off_power D h]
  exact Units.isUnit _

def scale : Index m → Rˣ :=
  Sum.elim (fun i => v.root (.inl i)) fun D =>
    if h : D.val ∈ U.vertices then v.root (.inr (D.strand h)) else (v.off_unit D h).unit

theorem scale_port (i : Port U) : v.scale (port U i) = v.root i := by
  rcases i with i|W
  · rfl
  simp only [scale,port,Sum.elim_inr,Tree.cut,dite_eq_left W.val.property]
  rfl

theorem power_scale (k : Index m) : v.scale k ^ r = x.base.link Fact.out v.meets k := by
  rcases k with i|D
  · exact v.power (.inl i)
  simp only [scale,Sum.elim_inr]
  split
  next h => exact v.power (.inr (D.strand h))
  next h => exact Units.ext (v.off_power D h)

def sectionVal (k : Index m) : R := (↑(v.scale k)⁻¹ : R) * x.sectionVal k

theorem section_power (k : Index m) : v.sectionVal k ^ r = v.base.sectionAt k := by
  rw [sectionVal,mul_pow,v.source_power,← v.power_scale,Units.val_pow_eq_pow_val,
    ← mul_assoc,← mul_pow,Units.inv_mul,one_pow,one_mul]

theorem node_power (W : U.Node) :
    v.sectionVal (.inr (Tree.cut W)) ^ r = v.base.normal W := by
  rw [section_power,Coarse.section_node]

def target : Slice U r R where
  shape := v.base.shape
  root W := v.sectionVal (.inr (Tree.cut W))
  admissible := by rw [funext v.node_power]; exact v.base.admissible

theorem target_base : v.target.base = v.base := Coarse.ext rfl (funext v.node_power)

theorem sections (k : Index m) : (v.scale k : R) * v.target.sectionVal k = x.sectionVal k := by
  rcases k with i|D
  · exact mul_zero _
  by_cases h : D.val ∈ U.vertices
  · change (v.scale _ : R) * v.target.sectionVal (.inr (Tree.cut (D.strand h))) = _
    rw [section_node]
    change (v.scale (.inr D) : R) * v.sectionVal (.inr D) = _
    rw [sectionVal,← mul_assoc,Units.mul_inv,one_mul]
  rw [section_outside _ _ h,mul_one]
  simp only [scale,Sum.elim_inr,dite_eq_right h]
  rfl

def arrow : Arrow x v.target where
  base := ⟨v.meets,v.target_base⟩
  scale := v.scale
  linear := v.power_scale
  sections := v.sections

def fill : Out x U := ⟨v.target,v.arrow⟩

end Choices

namespace Out

variable {x : Slice T r R}

def read (y : Out x U) : Choices x U where
  meets := y.arrow.base.meets
  root i := y.arrow.scale (port U i)
  power i := y.arrow.linear (port U i)

omit [NeZero r] in
theorem scale_outside (y : Out x U) (D : Cut m) (h : D.val ∉ U.vertices) :
    (y.arrow.scale (.inr D) : R) = x.sectionVal (.inr D) := by
  have e := y.arrow.sections (.inr D)
  rwa [section_outside _ _ h,mul_one] at e

omit [NeZero r] in
theorem read_injective : Function.Injective (read (x := x) (U := U)) := by
  intro y z h
  have e (k : Index m) : y.arrow.scale k = z.arrow.scale k := by
    rcases k with i|D
    · exact congrFun (congrArg Choices.root h) (.inl i)
    by_cases a : D.val ∈ U.vertices
    · exact congrFun (congrArg Choices.root h) (.inr (D.strand a))
    · exact Units.ext ((y.scale_outside D a).trans (z.scale_outside D a).symm)
  have t : y.target = z.target := by
    refine Slice.ext (congrArg Coarse.shape (y.arrow.base.eq.trans z.arrow.base.eq.symm))
      (funext fun W => ?_)
    let k : Index m := .inr (Tree.cut W)
    have g : y.target.sectionVal k = z.target.sectionVal k := by
      apply (y.arrow.scale k).isUnit.mul_right_inj.mp
      rw [y.arrow.sections,e,z.arrow.sections]
    exact (y.target.section_node W).symm.trans (g.trans (z.target.section_node W))
  cases y with
  | mk y f =>
    cases z with
    | mk z g =>
      change y = z at t
      subst z
      exact congrArg (Out.mk y) (Arrow.ext e)

theorem read_fill (v : Choices x U) : v.fill.read = v := Choices.ext v.scale_port

def equiv (x : Slice T r R) (U : Tree m) : Out x U ≃ Choices x U where
  toFun := read
  invFun := Choices.fill
  left_inv y := read_injective (read_fill y.read)
  right_inv := read_fill

def push (φ : R →ₐ[ℂ] S) (y : Out x U) : Out (x.push φ.toRingHom) U :=
  ⟨y.target.push φ.toRingHom,Arrow.push φ y.arrow⟩

omit [NeZero r] in
theorem read_push (φ : R →ₐ[ℂ] S) (y : Out x U) (i : Port U) :
    ((push φ y).read.root i : S) = φ (y.read.root i) := rfl

end Out

end Slice

end LeanK6.Divisibility.RootAlgebra
end
