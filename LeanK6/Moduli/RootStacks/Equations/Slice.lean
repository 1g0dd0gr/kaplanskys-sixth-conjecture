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

public import LeanK6.Moduli.RootStacks.Equations.Framed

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
variable {R S : Type} [CommRing R] [CommRing S]

structure Slice (T : Tree m) (r : ℕ) (R : Type) [CommRing R] where
  shape : T.Free → R
  root : T.Node → R
  admissible : IsUnit (denominator shape (fun V => root V ^ r))

namespace Slice

@[ext] theorem ext {x y : Slice T r R} (hs : x.shape = y.shape) (hr : x.root = y.root) :
    x = y := by cases x; cases y; congr

def push (f : R →+* S) (x : Slice T r R) : Slice T r S where
  shape := f ∘ x.shape
  root := f ∘ x.root
  admissible := by
    have h := x.admissible.map f
    rw [denominator_map] at h
    simpa only [Function.comp_def,map_pow] using h

def base (x : Slice T r R) : Coarse T R := ⟨x.shape,fun V => x.root V ^ r,x.admissible⟩

def sectionVal (x : Slice T r R) : Index m → R := Sum.elim (fun _ => 0)
  fun D => if h : D.val ∈ T.vertices then x.root (D.strand h) else 1

theorem section_node (x : Slice T r R) (V : T.Node) :
    x.sectionVal (.inr (Tree.cut V)) = x.root V := by
  simp only [sectionVal,Sum.elim_inr,Tree.cut,dite_eq_left V.val.property]
  rfl

theorem section_outside (x : Slice T r R) (D : Cut m) (h : D.val ∉ T.vertices) :
    x.sectionVal (.inr D) = 1 := by
  simp only [sectionVal,Sum.elim_inr,dite_eq_right h]

def frame [NeZero r] (x : Slice T r R) : Frame T r R where
  base := x.base
  coeff _ := 1
  sectionVal := x.sectionVal
  power k := by
    rw [Units.val_one,one_mul]
    rcases k with i|D
    · exact zero_pow (NeZero.ne r)
    simp only [sectionVal,Coarse.sectionAt,Sum.elim_inr]
    split
    · rfl
    · exact one_pow _
  mark _ := rfl

theorem frame_injective [NeZero r] : Function.Injective (frame (T := T) (r := r) (R := R)) := by
  intro x y h
  apply ext
  · exact congrArg (fun z => z.base.shape) h
  · funext V
    rw [← x.section_node V,← y.section_node V]
    exact congrArg (fun z => z.sectionVal (.inr (Tree.cut V))) h

theorem frame_push [NeZero r] (f : R →+* S) (x : Slice T r R) :
    (x.push f).frame = x.frame.push f := by
  refine Frame.ext (Coarse.ext rfl ?_) (funext fun _ => (map_one _).symm) ?_
  · exact funext fun V => (map_pow f (x.root V) r).symm
  · funext k
    change (x.push f).sectionVal k = f (x.sectionVal k)
    rcases k with i|D
    · exact (map_zero _).symm
    simp only [sectionVal,Sum.elim_inr]
    split
    · rfl
    · exact (map_one f).symm

def encode (x : Slice T r R) : Coordinates T → R := Sum.elim x.shape x.root

end Slice

def sliceDenom (T : Tree m) (r : ℕ) : MvPolynomial (Coordinates T) ℂ :=
  denominator (fun i => X (.inl i)) (fun V => X (.inr V) ^ r)

abbrev chart (T : Tree m) (r : ℕ) : Affine := Principal.space (sliceDenom T r)

theorem chart_smooth (T : Tree m) (r : ℕ) (hm : 2 ≤ m) :
    Algebraic.Smooth (chart T r) (m - 2) :=
  Principal.smooth _ _ (card_coordinates T hm)

variable [Algebra ℂ R] [Algebra ℂ S]

theorem slice_eval (a : Coordinates T → R) (r : ℕ) :
    aeval a (sliceDenom T r) = denominator (a ∘ Sum.inl) (fun V => a (.inr V) ^ r) := by
  have h := denominator_map (T := T) (R := MvPolynomial (Coordinates T) ℂ) (aeval a).toRingHom (fun i => X (.inl i)) (fun V => X (.inr V) ^ r)
  simpa only [sliceDenom,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,Function.comp_def,
    aeval_X,map_pow] using h

def chartPoints (T : Tree m) (r : ℕ) (R : Type) [CommRing R] [Algebra ℂ R] :
    (chart T r).Pt R ≃ Slice T r R where
  toFun x :=
    ⟨Principal.read (sliceDenom T r) x ∘ Sum.inl,Principal.read (sliceDenom T r) x ∘ Sum.inr,
      by have h := Principal.unit (sliceDenom T r) x; rw [slice_eval] at h; exact h⟩
  invFun y := Principal.ofUnit _ y.encode (by rw [slice_eval]; exact y.admissible)
  left_inv _ := by apply Principal.read_injective (sliceDenom T r); funext i; cases i <;> rfl
  right_inv _ := rfl

theorem read_chart (x : (chart T r).Pt R) :
    (chartPoints T r R x).encode = Principal.read (sliceDenom T r) x := by
  funext i; cases i <;> rfl

theorem chart_natural (f : R →ₐ[ℂ] S) (x : (chart T r).Pt R) :
    chartPoints T r S (Affine.push f x) = Slice.push f.toRingHom (chartPoints T r R x) := rfl

end LeanK6.Divisibility.RootAlgebra
end
