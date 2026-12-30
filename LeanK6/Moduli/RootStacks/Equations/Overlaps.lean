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

public import LeanK6.Moduli.RootStacks.Equations.Common
public import LeanK6.Moduli.RootStacks.Equations.Quotient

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

namespace Slice

omit [Algebra ℂ R] [Algebra ℂ S] in
theorem base_push (φ : R →+* S) (x : Slice T r R) :
    (x.push φ).base = x.base.push φ :=
  Coarse.ext rfl (funext fun V => (map_pow φ (x.root V) r).symm)

omit [Algebra ℂ R] [Algebra ℂ S] in
theorem section_push (φ : R →+* S) (x : Slice T r R) (k : Index m) :
    (x.push φ).sectionVal k = φ (x.sectionVal k) := by
  rcases k with i|D
  · exact (map_zero _).symm
  simp only [sectionVal,Sum.elim_inr]
  split
  · rfl
  · exact (map_one φ).symm

variable {U V W : Tree m} [Fact (2 ≤ m)]

structure Arrow (x : Slice T r R) (y : Slice U r R) where
  base : x.base.Common y.base
  scale : Index m → Rˣ
  linear : ∀ k, scale k ^ r = base.weight Fact.out k
  sections : ∀ k, (scale k : R) * y.sectionVal k = x.sectionVal k

namespace Arrow

variable {x : Slice T r R} {y : Slice U r R} {z : Slice V r R} {w : Slice W r R}

@[ext] theorem ext {f g : Arrow x y} (h : ∀ k, f.scale k = g.scale k) : f = g := by
  cases f; cases g
  congr
  exact funext h

def id (x : Slice T r R) : Arrow x x where
  base := .refl _
  scale _ := 1
  linear _ := by rw [one_pow,Coarse.Common.weight_refl]
  sections _ := one_mul _

def join (f : Arrow x y) (g : Arrow y z) : Arrow x z where
  base := f.base.trans g.base
  scale k := f.scale k * g.scale k
  linear k := by rw [mul_pow,f.linear,g.linear,f.base.weight_trans g.base]
  sections k := by rw [Units.val_mul,mul_assoc,g.sections,f.sections]

def inverse (f : Arrow x y) : Arrow y x where
  base := f.base.symm
  scale k := (f.scale k)⁻¹
  linear k := by rw [inv_pow,f.linear,f.base.weight_symm]
  sections k := by rw [← f.sections,← mul_assoc,Units.inv_mul,one_mul]

theorem assoc (f : Arrow x y) (g : Arrow y z) (h : Arrow z w) :
    (f.join g).join h = f.join (g.join h) :=
  ext fun _ => mul_assoc _ _ _

theorem id_join (f : Arrow x y) : (id x).join f = f := ext fun _ => one_mul _
theorem join_id (f : Arrow x y) : f.join (id y) = f := ext fun _ => mul_one _
theorem inv_join (f : Arrow x y) : f.inverse.join f = id y := ext fun _ => inv_mul_cancel _
theorem join_inv (f : Arrow x y) : f.join f.inverse = id x := ext fun _ => mul_inv_cancel _
theorem inv_inv (f : Arrow x y) : f.inverse.inverse = f := ext fun _ => _root_.inv_inv _



def push (φ : R →ₐ[ℂ] S) (f : Arrow x y) :
    Arrow (x.push φ.toRingHom) (y.push φ.toRingHom) where
  base := by rw [base_push,base_push]; exact f.base.push φ.toRingHom
  scale k := Units.map φ.toMonoidHom (f.scale k)
  linear k := by
    rw [← map_pow,f.linear]
    refine (f.base.weight_push φ.toRingHom Fact.out k).trans ?_
    congr 1 <;> exact (base_push _ _).symm
  sections k := by
    rw [section_push,section_push,← f.sections,map_mul]
    rfl

theorem push_id (φ : R →ₐ[ℂ] S) (x : Slice T r R) :
    push φ (id x) = id (x.push φ.toRingHom) :=
  ext fun _ => map_one _

theorem push_join (φ : R →ₐ[ℂ] S) (f : Arrow x y) (g : Arrow y z) :
    push φ (f.join g) = (push φ f).join (push φ g) :=
  ext fun _ => map_mul _ _ _

theorem push_inverse (φ : R →ₐ[ℂ] S) (f : Arrow x y) :
    push φ f.inverse = (push φ f).inverse :=
  ext fun _ => map_inv _ _

theorem push_refl (f : Arrow x y) : push (AlgHom.id ℂ R) f = f := ext fun _ => Units.ext rfl

theorem push_comp {A : Type} [CommRing A] [Algebra ℂ A] (φ : R →ₐ[ℂ] S) (ψ : S →ₐ[ℂ] A)
    (f : Arrow x y) : push ψ (push φ f) = push (ψ.comp φ) f := ext fun _ => Units.ext rfl

end Arrow

end Slice

end LeanK6.Divisibility.RootAlgebra
end
