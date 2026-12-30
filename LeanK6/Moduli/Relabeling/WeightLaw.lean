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

public import LeanK6.Moduli.RootStacks.Ratios.Slopes

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Ratios Ratios.Data

variable {m : ℕ} {T U : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]


namespace Weight

def tangent (d : Data m R) (i : Option (Fin m)) (A B : Distance m) : R :=
  i.elim (d.slope B A) fun _ => d.slope A B

def seam (d : Data m R) {V : T.Node} {W : U.Node} (A : Axis V) (B : Axis W) : R :=
  d.slope B.low A.low * d.slope A.high B.high

theorem self_slope (d : Data m R) (A : Distance m) : d.slope A A = 1 := by
  rw [Data.slope,(Data.Reads.one d A.ne).read_eq,(Data.Reads.zero d _ _).read_eq,sub_zero]

theorem self_tangent (d : Data m R) (i : Option (Fin m)) (A : Distance m) :
    tangent d i A A = 1 := by
  cases i <;> exact self_slope d A

theorem self_seam (d : Data m R) {V : T.Node} (A : Axis V) : seam d A A = 1 := by
  rw [seam,self_slope,self_slope,mul_one]

variable [Algebra ℂ R] [Algebra ℂ S] {t : Test T}
variable {A B C : Distance m}

theorem slope_trans (q : Coarse T R) (o : t.Open q)
    (a : ∀ x : Coarse T ℂ, t.Open x → A.Inside B x.curve)
    (b : ∀ x : Coarse T ℂ, t.Open x → B.Inside C x.curve) :
    (coordinates q).slope A B * (coordinates q).slope B C = (coordinates q).slope A C := by
  let c := fun x h => (a x h).trans (b x h)
  rw [slope_formula _ _ a q o,slope_formula _ _ b q o,slope_formula _ _ c q o]
  refine (Formula.ratio A B a * Formula.ratio B C b).equal _ ?_ q o
  intro x h
  change (Formula.ratio A B a).val x h * (Formula.ratio B C b).val x h =
    (Formula.ratio A C c).val x h
  rw [Formula.ratio_complex,Formula.ratio_complex,Formula.ratio_complex]
  obtain ⟨y,e⟩ := forget_surjective 1 x.curve
  have l : A.Inside B (forget y) := e.symm ▸ a x h
  have r : B.Inside C (forget y) := e.symm ▸ b x h
  rw [← e,← l.power,← r.power,← (l.trans r).power,pow_one,pow_one,pow_one]
  exact Distance.chain l r

theorem slope_push (q : Coarse T R) (o : t.Open q) (f : R →+* S)
    (a : ∀ x : Coarse T ℂ, t.Open x → A.Inside B x.curve) :
    f ((coordinates q).slope A B) = (coordinates (q.push f)).slope A B := by
  rw [slope_formula _ _ a q o,slope_formula _ _ a (q.push f) (t.push f o),Formula.map]

theorem tangent_trans (q : Coarse T R) (o : t.Open q) {i : Option (Fin m)}
    (a : ∀ x : Coarse T ℂ, t.Open x → A.At x.curve i)
    (b : ∀ x : Coarse T ℂ, t.Open x → B.At x.curve i)
    (c : ∀ x : Coarse T ℂ, t.Open x → C.At x.curve i) :
    tangent (coordinates q) i A B * tangent (coordinates q) i B C =
      tangent (coordinates q) i A C := by
  cases i
  · rw [mul_comm]
    exact slope_trans q o (fun x h => ((c x h).same (b x h)).le)
      (fun x h => ((b x h).same (a x h)).le)
  exact slope_trans q o (fun x h => ((a x h).same (b x h)).le)
    (fun x h => ((b x h).same (c x h)).le)

theorem tangent_push (q : Coarse T R) (o : t.Open q) (f : R →+* S) {i : Option (Fin m)}
    (a : ∀ x : Coarse T ℂ, t.Open x → A.At x.curve i)
    (b : ∀ x : Coarse T ℂ, t.Open x → B.At x.curve i) :
    f (tangent (coordinates q) i A B) = tangent (coordinates (q.push f)) i A B := by
  cases i
  · exact slope_push q o f (fun x h => ((b x h).same (a x h)).le)
  exact slope_push q o f (fun x h => ((a x h).same (b x h)).le)


variable {L M N : Tree m} {V : L.Node} {W : M.Node} {Y : N.Node}

theorem seam_trans (q : Coarse T R) (o : t.Open q)
    (a : InChart t L) (b : InChart t M) (c : InChart t N)
    (A : Axis V) (B : Axis W) (C : Axis Y)
    (e : V.val.val = W.val.val) (g : W.val.val = Y.val.val) :
    seam (coordinates q) A B * seam (coordinates q) B C = seam (coordinates q) A C := by
  rw [seam,seam,seam,mul_mul_mul_comm,mul_comm ((coordinates q).slope B.low A.low),
    slope_trans q o (fun x h => (C.low_agree B g.symm (c x h) (b x h)).le)
      (fun x h => (B.low_agree A e.symm (b x h) (a x h)).le),
    slope_trans q o (fun x h => A.high_le B e (a x h) (b x h))
      (fun x h => B.high_le C g (b x h) (c x h))]

theorem seam_push (q : Coarse T R) (o : t.Open q) (f : R →+* S)
    (a : InChart t L) (b : InChart t M)
    (A : Axis V) (B : Axis W) (e : V.val.val = W.val.val) :
    f (seam (coordinates q) A B) = seam (coordinates (q.push f)) A B := by
  rw [seam,seam,map_mul,
    slope_push q o f (fun x h => (B.low_agree A e.symm (b x h) (a x h)).le),
    slope_push q o f (fun x h => A.high_le B e (a x h) (b x h))]

theorem seam_section (q : Coarse T R) (o : t.Open q) (a : InChart t L) (b : InChart t M)
    (A : Axis V) (B : Axis W) (e : V.val.val = W.val.val) :
    seam (coordinates q) A B * (coordinates q).slope A.low A.high =
      (coordinates q).slope B.low B.high := by
  rw [seam,mul_right_comm,mul_assoc,
    slope_trans q o (fun x h => A.nested (a x h)) (fun x h => A.high_le B e (a x h) (b x h)),
    slope_trans q o (fun x h => (B.low_agree A e.symm (b x h) (a x h)).le)
      (fun x h => (A.nested (a x h)).trans (A.high_le B e (a x h) (b x h)))]

theorem normal (q : Coarse T R) (V : T.Node) :
    (coordinates q).slope (axis V).low (axis V).high = q.normal V := by
  have e : (coordinates q).Reads (axis V).i (axis V).j (axis V).k (q.normal V) :=
    Coarse.Reads.axis_normal q V
  change (coordinates q).read (axis V).i (axis V).j (axis V).k -
    (coordinates q).read (axis V).i (axis V).i (axis V).k = _
  rw [e.read_eq,(Data.Reads.zero _ _ _).read_eq,sub_zero]

end Weight

end LeanK6.Divisibility.RootAlgebra.LabelAction
end
