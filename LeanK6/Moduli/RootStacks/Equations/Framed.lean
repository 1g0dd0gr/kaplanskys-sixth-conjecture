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

public import LeanK6.Moduli.RootStacks.Equations.Coarse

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

abbrev FrameCoordinates (T : Tree m) := Coordinates T ⊕ Index m

namespace Framing

variable (a : FrameCoordinates T → R)

def free (s : T.Free) : R := a (.inl (.inl s))

def edge (V : T.Node) : R := a (.inl (.inr V))

def torus (k : Index m) : R := a (.inr k)

def normal (r : ℕ) (V : T.Node) : R :=
  torus a (.inr (Tree.cut V)) * edge a V ^ r

def polynomial (r : ℕ) : R := (∏ k : Index m, torus a k) * denominator (free a) (normal a r)

theorem polynomial_map (f : R →+* S) (r : ℕ) :
    f (polynomial a r) = polynomial (f ∘ a) r := by
  rw [polynomial,map_mul,map_prod,denominator_map]
  have h : f ∘ normal a r = normal (f ∘ a) r := by
    funext V
    rw [Function.comp_apply,normal,map_mul,map_pow]
    rfl
  rw [h]; rfl

theorem valid (r : ℕ) :
    IsUnit (polynomial a r) ↔
    (∀ k, IsUnit (torus a k)) ∧ IsUnit (denominator (free a) (normal a r)) := by
  simp only [polynomial,IsUnit.mul_iff,IsUnit.prod_iff,Finset.mem_univ,forall_true_left]

variable (h : IsUnit (polynomial a r))

def value : Index m → R :=
  Sum.elim (fun _ => 0) fun D =>
    if b : D.val ∈ T.vertices then edge a (D.strand b) else torus a (.inr D)

def invertible (k : Index m) : Rˣ := (((valid a r).mp h).1 k).unit

def coefficient : Index m → Rˣ :=
  Sum.elim (fun i => invertible a h (.inl i)) fun D =>
    if D.val ∈ T.vertices then invertible a h (.inr D) else (invertible a h (.inr D))⁻¹ ^ r

def decode [NeZero r] : Frame T r R where
  base := ⟨free a, normal a r, ((valid a r).mp h).2⟩
  coeff := coefficient a h
  sectionVal := value a
  mark i := rfl
  power k := by
    rcases k with i|D
    · change _ * (0 : R) ^ r = 0
      rw [zero_pow (NeZero.ne r),mul_zero]
    simp only [coefficient,value,Sum.elim_inr,Coarse.sectionAt]
    split
    next => rfl
    next =>
      rw [Units.val_pow_eq_pow_val,← mul_pow]
      change (↑(invertible a h (.inr D))⁻¹ * ↑(invertible a h (.inr D)) : R) ^ r = 1
      rw [Units.inv_mul,one_pow]

def encode (x : Frame T r R) : FrameCoordinates T → R :=
  Sum.elim (Sum.elim x.base.shape (fun V => x.sectionVal (.inr (Tree.cut V))))
    (Sum.elim (fun i => x.coeff (.inl i)) fun D =>
      if D.val ∈ T.vertices then x.coeff (.inr D) else x.sectionVal (.inr D))

theorem normal_encode (x : Frame T r R) : normal (encode x) r = x.base.normal := by
  funext V
  simp only [normal,torus,edge,encode,Sum.elim_inr,Sum.elim_inl,Tree.cut,
    ite_eq_left V.val.property]
  exact (x.normal_eq V).symm

theorem valid_encode [NeZero r] (x : Frame T r R) : IsUnit (polynomial (encode x) r) := by
  rw [valid,normal_encode]
  refine ⟨?_,x.base.admissible⟩
  rintro (i|D)
  · exact (x.coeff (.inl i)).isUnit
  simp only [torus,encode,Sum.elim_inr]
  split
  · exact (x.coeff (.inr D)).isUnit
  next b => exact x.off_unit D b

theorem encode_decode [NeZero r] : encode (decode a h) = a := by
  funext i
  rcases i with (s|V)|(j|D)
  · rfl
  · simp only [encode,decode,value,Tree.cut,Sum.elim_inr,Sum.elim_inl,dite_eq_left V.val.property]
    rfl
  · rfl
  simp only [encode,decode,value,coefficient,Sum.elim_inr]
  split <;> rfl

theorem encode_injective [NeZero r] : Function.Injective (encode (T := T) (R := R) (r := r)) := by
  intro x y e
  have es : x.sectionVal = y.sectionVal := by
    funext k
    rcases k with j|D
    · rw [x.mark,y.mark]
    by_cases b : D.val ∈ T.vertices
    · exact congrFun e (.inl (.inr (D.strand b)))
    have g := congrFun e (.inr (.inr D))
    simpa only [encode,Sum.elim_inr,ite_eq_right b] using g
  refine Frame.ext (Coarse.ext ?_ ?_) ?_ es
  · exact congrArg free e
  · rw [← normal_encode x,e,normal_encode y]
  · funext k
    apply Units.ext
    rcases k with j|D
    · exact congrFun e (.inr (.inl j))
    by_cases b : D.val ∈ T.vertices
    · have g := congrFun e (.inr (.inr D))
      simpa only [encode,Sum.elim_inr,ite_eq_left b] using g
    · apply ((x.off_unit D b).pow r).mul_left_injective
      dsimp only
      rw [x.off_eq D b,es,y.off_eq D b]

theorem decode_encode [NeZero r] (x : Frame T r R) :
    decode (encode x) (valid_encode x) = x := encode_injective (encode_decode _ _)

theorem encode_push (f : R →+* S) (x : Frame T r R) :
    encode (Frame.push f x) = f ∘ encode x := by
  funext i
  rcases i with (s|V)|(j|D)
  · rfl
  · rfl
  · rfl
  simp only [encode,Function.comp_apply,Sum.elim_inr]
  split <;> rfl

end Framing

def frameDenom (T : Tree m) (r : ℕ) : MvPolynomial (FrameCoordinates T) ℂ :=
  Framing.polynomial X r

abbrev framed (T : Tree m) (r : ℕ) : Affine := Principal.space (frameDenom T r)

theorem framed_smooth (T : Tree m) (r : ℕ) (hm : 2 ≤ m) :
    Algebraic.Smooth (framed T r) (m - 2 + Fintype.card (Index m)) := by
  apply Principal.smooth
  rw [Fintype.card_sum,card_coordinates T hm]

variable [Algebra ℂ R] [Algebra ℂ S]

theorem frame_eval (a : FrameCoordinates T → R) (r : ℕ) :
    aeval a (frameDenom T r) = Framing.polynomial a r := by
  have g := Framing.polynomial_map (X : FrameCoordinates T → MvPolynomial (FrameCoordinates T) ℂ)
    (aeval a).toRingHom r
  have e : ((aeval a).toRingHom ∘ (X : FrameCoordinates T → MvPolynomial (FrameCoordinates T) ℂ)) =
      a := funext fun _ => aeval_X _ _
  rw [e] at g
  exact g

variable [NeZero r]

def framedPoints (T : Tree m) (r : ℕ) [NeZero r] (R : Type) [CommRing R] [Algebra ℂ R] :
    (framed T r).Pt R ≃ Frame T r R where
  toFun x := Framing.decode (Principal.read (frameDenom T r) x)
    (by rw [← frame_eval]; exact Principal.unit _ _)
  invFun y := Principal.ofUnit (frameDenom T r) (Framing.encode y)
    (by rw [frame_eval]; exact Framing.valid_encode _)
  left_inv _ := Principal.read_injective _ (Framing.encode_decode _ _)
  right_inv y := Framing.decode_encode y

theorem read_framed (x : (framed T r).Pt R) :
    Framing.encode (framedPoints T r R x) = Principal.read (frameDenom T r) x :=
  Framing.encode_decode _ _

theorem framed_natural (f : R →ₐ[ℂ] S) (x : (framed T r).Pt R) :
    framedPoints T r S (Affine.push f x) = Frame.push f.toRingHom (framedPoints T r R x) := by
  apply Framing.encode_injective
  rw [read_framed,Framing.encode_push,read_framed]
  rfl

end LeanK6.Divisibility.RootAlgebra
end
