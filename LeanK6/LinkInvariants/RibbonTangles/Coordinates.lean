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

public import LeanK6.LinkInvariants.RibbonTangles.Oriented
public import LeanK6.LinkInvariants.RibbonTangles.Coupons

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Exact Hom-space coordinates on the chosen cables (§5.2) -/

noncomputable section
namespace LeanK6.Ribbon
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian
open Module Matrix
open scoped Kronecker TensorProduct

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5200

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {d : Fin n → ℕ} {ρ : J ≃ₐ[K] SplitAlg K d}
    {T : Crossing K J} {hs : Function.Involutive (HopfAlgebra.antipode K (A := J))}



open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.Flag.TensorSlots
open LeanK6.TraceBounds

variable {H ι : Type} [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {x : Slot ι → K} {b : Basis ι K H} {hb : Fits b t}

attribute [local implicit_reducible] Letter.tensor Letter.empty State.contra State.sumWord


open LeanK6.TraceBounds.AntipodeTrace LeanK6.IntegralTensors.Orbit

namespace Realization

variable [CharZero K] [∀ i, NeZero (d i)]
    (r : Realization t (read b) J) (ρ : J ≃ₐ[K] SplitAlg K d) (L : Integral K J)
    {U V W Z : Letter.{0} t (read b)}


def encode (U V : Letter.{0} t (read b)) :
    Maps U V ≃ₗ[K] Rep.Maps (r.act U) (r.act V) :=
  LinearEquiv.ofEq _ _ (r.maps U V)

def basis {m : ℕ} (B : Basis (Fin m) K (Maps U V)) :
    Basis (Fin m) K (Rep.Maps (r.act U) (r.act V)) := B.map (r.encode U V)

abbrev word (u : Form b hb U) : Signed ρ r.T r.invol where
  V := U.V
  P := r.act U
  chart := r.frame ρ u

abbrev cable (a : Color b hb) : Cable ρ r.T r.invol L a.d :=
  Cable.wire L (r.word ρ a.u) (r.word ρ a.v) (r.basis a.B)

theorem read_out (u : Form b hb U) (v : Form b hb V)
    {m : ℕ} (B : Basis (Fin m) K (Maps U V)) (i : Fin m)
    (f : Matrix V.V U.V K) (hf : f ∈ Maps U V) :
    ((show Matrix Unit (U.V × V.V) K from (r.cable ρ L (color u v B)).row i) * Rep.column f) () () = B.repr ⟨f,hf⟩ i :=
  Cable.test_vector L (r.word ρ u) (r.word ρ v) (r.basis B) i (r.encode U V ⟨f,hf⟩)

theorem read_pair (u : Form b hb U) (v : Form b hb V)
    {m k : ℕ} (A : Basis (Fin m) K (Maps U V)) (B : Basis (Fin k) K (Maps V U))
    (i : Fin m) (j : Fin k) :
    (Rep.traceOut K U.V V.V *
      tall (X := U.V × V.V) (Y := V.V × U.V) ((r.cable ρ L (color u v A)).col i) ((r.cable ρ L (color v u B)).col j)) () () =
        Matrix.trace ((B j).val * (A i).val) :=
  Cable.pairing L (r.word ρ u) (r.word ρ v) (r.basis A) (r.basis B) i j

/-- In the opposite space the input basis is independent of the first
one. The trace equation, tested on every column, uniquely identifies
the inverse pairing in those coordinates. -/
theorem read_inverse [Module.Finite K J] (u : Form b hb U) (v : Form b hb V)
    {m k : ℕ} (A : Basis (Fin m) K (Maps U V)) (B : Basis (Fin k) K (Maps V U))
    (e : Maps V U ≃ₗ[K] Dual K (Maps U V))
    (he : ∀ g f, e g f = Matrix.trace (g.val * f.val)) (i : Fin m) (j : Fin k) :
    (wide (X := U.V × V.V) (Y := V.V × U.V) ((r.cable ρ L (color u v A)).row i) ((r.cable ρ L (color v u B)).row j) *
      Rep.traceIn K V.V U.V) () () = B.repr (e.symm (A.coord i)) j := by
  let C := Rep.cogram (r.act V) (r.act U) L r.invol (r.basis B) (r.basis A)
  have hC (a : Fin m) : ∑ j, C i j * Matrix.trace ((B j).val * (A a).val) =
      if i = a then 1 else 0 := by
    change (C * Rep.gram (r.act V) (r.act U) (r.basis B) (r.basis A)) i a = _
    rw [show C * Rep.gram (r.act V) (r.act U) (r.basis B) (r.basis A) = 1 from
      Rep.cogram_gram _ _ _ _ _ _,Matrix.one_apply]
  have h : e.symm (A.coord i) = ∑ j, C i j • B j := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply,map_sum]
    refine A.ext fun a => ?_
    simp only [LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,he,hC,
      Basis.coord_apply,Basis.repr_self_apply]
    simp [eq_comm]
  calc
    _ = C i j := Cable.copairing L (r.word ρ u) (r.word ρ v) (r.basis A) (r.basis B) i j
    _ = _ := by
      rw [h]
      simp [map_sum,sum_apply,Finsupp.single_apply]

end Realization
end LeanK6.Ribbon
