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

public import LeanK6.LinkInvariants.RibbonTangles.Retract
public import LeanK6.LinkInvariants.RibbonTangles.Order

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The spanning-tree join with a single connecting cable (§5.2) -/

noncomputable section
namespace LeanK6.Ribbon
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian
open BraidClosure Module Matrix
open scoped Kronecker TensorProduct

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5200

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {d : Fin n → ℕ} {ρ : J ≃ₐ[K] SplitAlg K d}
    {T : Crossing K J} {hs : Function.Involutive (HopfAlgebra.antipode K (A := J))}



open LeanK6.TraceBounds.AntipodeTrace LeanK6.IntegralTensors.Orbit

variable [CharZero K] [∀ i, NeZero (d i)]


namespace Cable

open Signed
variable {m : ℕ} {L : Integral K J} (C : Cable ρ T hs L m)
    (U V W Z : Signed ρ T hs)
    (f : Matrix (C.X.V × V.V) U.V K) (g : Matrix Z.V (C.X.V × W.V) K)


/-- Join the first output of the first diagram to the first input of the
second. The whole cable crosses the other outputs before the join. -/
def stitch : Matrix (V.V × Z.V) (U.V × W.V) K :=
  ((1 : Matrix V.V V.V K) ⊗ₖ g) *
    (Rep.shift K (Equiv.prodAssoc V.V C.X.V W.V) *
      ((Rep.crossing C.X.P V.P T * f) ⊗ₖ (1 : Matrix W.V W.V K)))

theorem stitch_arrow (hf : Arrow U (C.X.tensor V) f) (hg : Arrow (C.X.tensor W) Z g) :
    Arrow (U.tensor W) (V.tensor Z) (C.stitch U V W Z f g) :=
  (((hf.trans (Arrow.cross _ _)).pair (Arrow.ident W)).trans
    (Arrow.assoc _ _ _)).trans ((Arrow.ident V).pair hg)

theorem stitch_value (hf : Arrow U (C.X.tensor V) f)
    (u : Matrix U.V Unit K) (w : Matrix W.V Unit K)
    (v : Matrix Unit V.V K) (z : Matrix Unit Z.V K)
    (hu : Rep.Hom (Rep.unit K J) U.P u) (hv : Rep.Hom V.P (Rep.unit K J) v) :
    (wide v z * C.stitch U V W Z f g * tall u w) () () =
      ∑ i, (wide (C.row i) v * f * u) () () * (z * g * tall (C.col i) w) () () := by
  have h := squeeze_hom hv (Rep.comp _ _ _ hu (hf.trans (Arrow.cross _ _)).hom)
  rw [stitch,← Matrix.mul_assoc (wide v z),wide_mul,Matrix.mul_one,
    ← Matrix.mul_assoc (wide v (z*g)),Matrix.mul_assoc _ _ (tall u w),
    tall_mul,Matrix.one_mul,squeeze_value,C.retract _ _ _ h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [squeeze_test,← Matrix.mul_assoc _ _ u,← Matrix.mul_assoc _ (Rep.crossing _ _ _),
    wide_cross _ _ T (C.covector i) hv]

end Cable

namespace Pack

variable {I : Type*} {m : I → ℕ} {L : Integral K J}
    (A : ∀ i, Cable ρ T hs L (m i)) {E : Type} [DecidableEq E]
    {c : E → I} {e : E} {u v w z : List E}

attribute [local implicit_reducible] bundle

theorem join {F G : Chart K m c} (hF : Shows (drawn A) c u (e :: v) F)
    (hG : Shows (drawn A) c (e :: w) z G) (hev : e ∉ v) (hew : e ∉ w) :
    Shows (drawn A) c (u ++ w) (v ++ z) (splice e F G) := by
  obtain ⟨f,hf,h₁⟩ := (show_iff A).mp hF
  obtain ⟨g,hg,h₂⟩ := (show_iff A).mp hG
  obtain ⟨a,ha,h₃⟩ := separate A c u w
  obtain ⟨b,hb,h₄⟩ := combine A c v z
  let U := ends A c u
  let V := ends A c v
  let W := ends A c w
  let Z := ends A c z
  let B := A (c e)
  let M := B.stitch U V W Z f g
  have hM : Signed.Arrow (U.tensor W) (V.tensor Z) M := B.stitch_arrow U V W Z f g hf hg
  refine (show_iff A).mpr ⟨_,(ha.trans hM).trans hb,fun x y => ?_⟩
  rw [← Matrix.mul_assoc (down A c (v ++ z) y) b,h₄,
    Matrix.mul_assoc _ (M*a),Matrix.mul_assoc M a,h₃,
    ← Matrix.mul_assoc _ M,B.stitch_value U V W Z f g hf _ _ _ _
      (col_hom A _ _) (row_hom A _ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd : down A c v (Function.update y e j) = down A c v y :=
    congrArg (row A (v.map c)) (pick_update hev y j)
  have hu : up A c w (Function.update x e j) = up A c w x :=
    congrArg (col A (w.map c)) (pick_update hew x j)
  rw [h₁,h₂,down_cons,up_cons,hd,hu,Function.update_self,Function.update_self]

end Pack
end LeanK6.Ribbon
