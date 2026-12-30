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

namespace Frame

variable {U V W : Tree m} [Fact (2 ≤ m)]

structure Transport (x : Frame T r R) (y : Frame U r R) where
  base : x.base.Common y.base
  scale : Index m → Rˣ
  linear : ∀ k, x.coeff k * scale k ^ r = base.weight Fact.out k * y.coeff k
  sections : ∀ k, (scale k : R) * y.sectionVal k = x.sectionVal k

namespace Transport

variable {x : Frame T r R} {y : Frame U r R} {z : Frame V r R} {w : Frame W r R}

@[ext] theorem ext {f g : Transport x y} (h : ∀ k, f.scale k = g.scale k) : f = g := by
  cases f; cases g
  congr
  exact funext h

def id (x : Frame T r R) : Transport x x where
  base := .refl _
  scale _ := 1
  linear _ := by rw [one_pow,Coarse.Common.weight_refl,mul_one,one_mul]
  sections _ := one_mul _

def join (f : Transport x y) (g : Transport y z) : Transport x z where
  base := f.base.trans g.base
  scale k := f.scale k * g.scale k
  linear k := by rw [mul_pow,← mul_assoc,f.linear,mul_assoc,g.linear,← mul_assoc,
    f.base.weight_trans g.base]
  sections k := by rw [Units.val_mul,mul_assoc,g.sections,f.sections]

def inverse (f : Transport x y) : Transport y x where
  base := f.base.symm
  scale k := (f.scale k)⁻¹
  linear k := by
    apply mul_left_cancel (a := f.base.weight Fact.out k)
    rw [← mul_assoc,← f.linear,f.base.weight_symm,← mul_assoc,mul_inv_cancel,one_mul,
      mul_assoc,inv_pow,mul_inv_cancel,mul_one]
  sections k := by rw [← f.sections,← mul_assoc,Units.inv_mul,one_mul]

theorem assoc (f : Transport x y) (g : Transport y z) (h : Transport z w) :
    (f.join g).join h = f.join (g.join h) :=
  ext fun _ => mul_assoc _ _ _

theorem id_join (f : Transport x y) : (id x).join f = f := ext fun _ => one_mul _
theorem join_id (f : Transport x y) : f.join (id y) = f := ext fun _ => mul_one _
theorem inv_join (f : Transport x y) : f.inverse.join f = id y := ext fun _ => inv_mul_cancel _
theorem join_inv (f : Transport x y) : f.join f.inverse = id x := ext fun _ => mul_inv_cancel _
theorem inv_inv (f : Transport x y) : f.inverse.inverse = f := ext fun _ => _root_.inv_inv _

def push (φ : R →ₐ[ℂ] S) (f : Transport x y) :
    Transport (x.push φ.toRingHom) (y.push φ.toRingHom) where
  base := f.base.push φ.toRingHom
  scale k := Units.map φ.toMonoidHom (f.scale k)
  linear k := by
    have e := congrArg (Units.map φ.toRingHom.toMonoidHom) (f.linear k)
    rw [map_mul,map_pow,map_mul,f.base.weight_push] at e
    exact e
  sections k := by
    have e := congrArg φ (f.sections k)
    rw [map_mul] at e
    exact e

theorem push_id (φ : R →ₐ[ℂ] S) (x : Frame T r R) :
    push φ (id x) = id (x.push φ.toRingHom) :=
  ext fun _ => map_one _

theorem push_join (φ : R →ₐ[ℂ] S) (f : Transport x y) (g : Transport y z) :
    push φ (f.join g) = (push φ f).join (push φ g) :=
  ext fun _ => map_mul _ _ _

theorem push_inverse (φ : R →ₐ[ℂ] S) (f : Transport x y) :
    push φ f.inverse = (push φ f).inverse :=
  ext fun _ => map_inv _ _

theorem push_refl (f : Transport x y) : push (AlgHom.id ℂ R) f = f := ext fun _ => Units.ext rfl

theorem push_comp {A : Type} [CommRing A] [Algebra ℂ A] (φ : R →ₐ[ℂ] S) (ψ : S →ₐ[ℂ] A)
    (f : Transport x y) : push ψ (push φ f) = push (ψ.comp φ) f := ext fun _ => Units.ext rfl

def cast {x' : Frame T r R} {y' : Frame U r R} (f : Transport x y)
    (h : x = x') (k : y = y') : Transport x' y' := h ▸ k ▸ f

theorem scale_cast {x' : Frame T r R} {y' : Frame U r R} (f : Transport x y)
    (h : x = x') (k : y = y') (i : Index m) : (f.cast h k).scale i = f.scale i := by
  subst x' y'; rfl

end Transport
end Frame

namespace Slice.Arrow

variable {U V : Tree m} [Fact (2 ≤ m)] [NeZero r]
variable {x : Slice T r R} {y : Slice U r R} {z : Slice V r R}

def transport (x : Slice T r R) (y : Slice U r R) :
    Arrow x y ≃ Frame.Transport x.frame y.frame where
  toFun f := ⟨f.base,f.scale,fun k => by
    change 1 * _ = _ * 1
    rw [one_mul,mul_one]; exact f.linear k,f.sections⟩
  invFun f := ⟨f.base,f.scale,fun k => by
    have e := f.linear k
    change 1 * _ = _ * 1 at e
    rw [one_mul,mul_one] at e
    exact e,f.sections⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem transport_id (x : Slice T r R) :
    transport _ _ (id x) = Frame.Transport.id x.frame := rfl

theorem transport_join (f : Arrow x y) (g : Arrow y z) :
    transport _ _ (f.join g) = (transport _ _ f).join (transport _ _ g) := rfl

theorem transport_push (φ : R →ₐ[ℂ] S) (f : Arrow x y) :
    (transport _ _ (push φ f)).cast (x.frame_push φ.toRingHom) (y.frame_push φ.toRingHom) =
      Frame.Transport.push φ (transport _ _ f) :=
  Frame.Transport.ext fun _ => Frame.Transport.scale_cast _ _ _ _

end Slice.Arrow

end LeanK6.Divisibility.RootAlgebra
end
