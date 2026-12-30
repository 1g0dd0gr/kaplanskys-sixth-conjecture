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

public import LeanK6.Moduli.RootStacks.Equations.Choices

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

variable {U V : Tree m} [Fact (2 ≤ m)]

structure ArrowPoint (T U : Tree m) (r : ℕ) (R : Type) [CommRing R] [Algebra ℂ R] where
  source : Slice T r R
  target : Slice U r R
  arrow : Slice.Arrow source target

namespace ArrowPoint

variable {A : Type} [CommRing A] [Algebra ℂ A]

def push (f : R →ₐ[ℂ] S) (a : ArrowPoint T U r R) : ArrowPoint T U r S :=
  ⟨a.source.push f.toRingHom,a.target.push f.toRingHom,Slice.Arrow.push f a.arrow⟩

def root (a : ArrowPoint T U r R) (i : Port U) : Rˣ := a.arrow.scale (port U i)

theorem root_pow (a : ArrowPoint T U r R) (i : Port U) :
    a.root i ^ r = a.source.base.link Fact.out a.arrow.base.meets (port U i) := a.arrow.linear _

theorem power (a : ArrowPoint T U r R) (i : Port U) :
    (a.root i : R) ^ r = (a.source.base.link Fact.out a.arrow.base.meets (port U i) : R) :=
  congrArg Units.val (a.root_pow i)

@[ext] theorem ext {a b : ArrowPoint T U r R} (e : a.source = b.source)
    (k : ∀ i, (a.root i : R) = (b.root i : R)) : a = b := by
  obtain ⟨x,y,f⟩ := a
  obtain ⟨z,w,g⟩ := b
  change x = z at e
  subst z
  let u : Slice.Out x U := ⟨y,f⟩
  let v : Slice.Out x U := ⟨w,g⟩
  have h : u = v := Slice.Out.read_injective (Slice.Choices.ext fun i => Units.ext (k i))
  exact congrArg (fun z => ArrowPoint.mk x z.target z.arrow) h

theorem push_refl (a : ArrowPoint T U r R) : push (AlgHom.id ℂ R) a = a :=
  ext rfl fun _ => rfl

theorem push_comp (f : R →ₐ[ℂ] S) (g : S →ₐ[ℂ] A) (a : ArrowPoint T U r R) :
    push g (push f a) = push (g.comp f) a := ext rfl fun _ => rfl

theorem root_push (f : R →ₐ[ℂ] S) (a : ArrowPoint T U r R) (i : Port U) :
    (root (push f a) i : S) = f (a.root i) := rfl

def inverse (a : ArrowPoint T U r R) : ArrowPoint U T r R := ⟨a.target,a.source,a.arrow.inverse⟩

theorem inverse_inverse (a : ArrowPoint T U r R) : a.inverse.inverse = a :=
  ext rfl fun _ => congrArg Units.val (inv_inv _)

theorem inverse_push (f : R →ₐ[ℂ] S) (a : ArrowPoint T U r R) :
    (push f a).inverse = push f a.inverse :=
  ext rfl fun _ => congrArg Units.val (map_inv _ _).symm

variable [NeZero r]

def ofChoices {x : Slice T r R} (v : Slice.Choices x U) : ArrowPoint T U r R :=
  ⟨x,v.target,v.arrow⟩

theorem ofChoices_root {x : Slice T r R} (v : Slice.Choices x U) (i : Port U) :
    (ofChoices v).root i = v.root i := v.scale_port i

end ArrowPoint

end LeanK6.Divisibility.RootAlgebra
end
