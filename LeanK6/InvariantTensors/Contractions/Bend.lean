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

public import LeanK6.LinkInvariants.RibbonTangles.Structural
public import LeanK6.TensorNorms.SimpleObjects.Adjunction
public import LeanK6.TensorNorms.TensorWords.StructuralMorphisms

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7800

namespace LeanK6.Divisibility.TensorContractions

open LeanK6.GroundField LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.Flag.TensorSlots
open LeanK6.TraceBounds LeanK6.TraceBounds.AntipodeTrace LeanK6.IntegralTensors.Orbit
open LeanK6.Ribbon LeanK6.Simple Module Matrix
open scoped Kronecker TensorProduct

attribute [local implicit_reducible] Letter.tensor Letter.empty State.contra State.sumWord

variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} {hb : Fits b t}
    {U V W X Y Z : Letter.{0} t (read b)}


/-- Coupon-free words of morphisms.  These are built solely from
the structural constants, tensoring and composition. -/
inductive Plain (s : Function.Involutive (HopfAlgebra.antipode K (A := H))) : ∀ {X Y : Letter.{0} t (read b)},
    Form b hb X → Form b hb Y → Matrix Y.V X.V K → Prop
  | constant {X Y : Letter.{0} t (read b)} {x : Form b hb X} {y : Form b hb Y} {f} :
      Free s x y f → Plain s x y f
  | comp {X Y Z : Letter.{0} t (read b)} {x : Form b hb X} {y : Form b hb Y} {z : Form b hb Z} {f g} :
      Plain s y z g → Plain s x y f → Plain s x z (g * f)
  | tensor {X Y U V : Letter.{0} t (read b)} {x : Form b hb X} {y : Form b hb Y} {u : Form b hb U} {v : Form b hb V}
      {f g} : Plain s x y f → Plain s u v g → Plain s (x.tensor u) (y.tensor v) (f ⊗ₖ g)

/-- A structural operation on Hom spaces in which the variable morphism occurs exactly
once. The operations include bending a strand on either side. -/
inductive Unary (s : Function.Involutive (HopfAlgebra.antipode K (A := H))) (x : Form b hb X) (y : Form b hb Y) :
    ∀ {U V : Letter.{0} t (read b)}, Form b hb U → Form b hb V →
      (Matrix Y.V X.V K → Matrix V.V U.V K) → Prop
  | input : Unary s x y x y id
  | post {U V W : Letter.{0} t (read b)} {u : Form b hb U} {v : Form b hb V} {w : Form b hb W} {F g} :
      Unary s x y u v F → Plain s v w g → Unary s x y u w (fun f => g * F f)
  | pre {U V W : Letter.{0} t (read b)} {u : Form b hb U} {v : Form b hb V} {w : Form b hb W} {F g} :
      Unary s x y u v F → Plain s w u g → Unary s x y w v (fun f => F f * g)
  | tensorLeft {U V W Z : Letter.{0} t (read b)} {u : Form b hb U} {v : Form b hb V} {w : Form b hb W} {z : Form b hb Z}
      {F g} : Unary s x y u v F → Plain s w z g →
      Unary s x y (w.tensor u) (z.tensor v) (fun f => g ⊗ₖ F f)
  | tensorRight {U V W Z : Letter.{0} t (read b)} {u : Form b hb U} {v : Form b hb V} {w : Form b hb W} {z : Form b hb Z}
      {F g} : Unary s x y u v F → Plain s w z g →
      Unary s x y (u.tensor w) (v.tensor z) (fun f => F f ⊗ₖ g)

variable {s : Function.Involutive (HopfAlgebra.antipode K (A := H))} {x : Form b hb X} {y : Form b hb Y}
    {u : Form b hb U} {v : Form b hb V} {w : Form b hb W} {z : Form b hb Z}
    {F : Matrix Y.V X.V K → Matrix V.V U.V K}

theorem Plain.maps {g : Matrix V.V U.V K} (p : Plain s u v g) : g ∈ Maps U V := by
  induction p with
  | constant h => exact AllWords.legal b hb s h
  | comp _ _ hf hg => exact Maps.comp hf hg
  | tensor _ _ hf hg => exact Maps.tensor b hb hf hg

theorem Unary.maps (p : Unary s x y u v F) {f : Matrix Y.V X.V K}
    (hf : f ∈ Maps X Y) : F f ∈ Maps U V := by
  induction p with
  | input => exact hf
  | post _ h ih => exact Maps.comp h.maps ih
  | pre _ h ih => exact Maps.comp ih h.maps
  | tensorLeft _ h ih => exact Maps.tensor b hb h.maps ih
  | tensorRight _ h ih => exact Maps.tensor b hb ih h.maps


/-- The Hom operation is linear because the variable occurs exactly once. -/
def Unary.linear (p : Unary s x y u v F) : Maps X Y →ₗ[K] Maps U V where
  toFun f := ⟨F f.val,p.maps f.property⟩
  map_add' f g := by
    apply Subtype.ext
    change F (f.val + g.val) = F f.val + F g.val
    induction p with
    | input => rfl
    | post _ _ ih => simp only [ih, Matrix.mul_add]
    | pre _ _ ih => simp only [ih, Matrix.add_mul]
    | tensorLeft _ _ ih => simp only [ih, Matrix.kronecker_add]
    | tensorRight _ _ ih => simp only [ih, Matrix.add_kronecker]
  map_smul' c f := by
    apply Subtype.ext
    change F (c • f.val) = c • F f.val
    induction p with
    | input => rfl
    | post _ _ ih => simp only [ih, Matrix.mul_smul]
    | pre _ _ ih => simp only [ih, Matrix.smul_mul]
    | tensorLeft _ _ ih => simp only [ih, Matrix.kronecker_smul]
    | tensorRight _ _ ih => simp only [ih, Matrix.smul_kronecker]

section Bend
variable (s : Function.Involutive (HopfAlgebra.antipode K (A := H))) (u : Form b hb U) (v : Form b hb V) (w : Form b hb W)

/-- The left adjunction and its inverse, in arbitrary Hom dimensions. -/
theorem bend_left :
    Unary s w (u.tensor v) ((u.dual s).tensor w) v
      (fun (f : Matrix (U.V × V.V) W.V K) => closeLeft K V.V U.V * ((1 : Matrix U.V U.V K) ⊗ₖ f)) :=
  (Unary.input.tensorLeft (.constant (.ident (u.dual s)))).post
    (.comp (.comp (.constant (.lunit v))
      (.tensor (.constant (.capLeft u)) (.constant (.ident v))))
      (.constant (.assocInv (u.dual s) u v)))

theorem unbend_left :
    Unary s ((u.dual s).tensor w) v w (u.tensor v)
      (fun (f : Matrix V.V (U.V × W.V) K) => ((1 : Matrix U.V U.V K) ⊗ₖ f) * openLeft K W.V U.V) :=
  (Unary.input.tensorLeft (.constant (.ident u))).pre
    (.comp (.comp (.constant (.assoc u (u.dual s) w))
      (.tensor (.constant (.cupLeft u)) (.constant (.ident w))))
      (.constant (.lunitInv w)))

/-- The right adjunction and its inverse, with reversed order of duals. -/
theorem bend_right :
    Unary s w (v.tensor u) (w.tensor (u.dual s)) v
      (fun (f : Matrix (V.V × U.V) W.V K) => closeRight K V.V U.V * (f ⊗ₖ (1 : Matrix U.V U.V K))) :=
  (Unary.input.tensorRight (.constant (.ident (u.dual s)))).post
    (.comp (.comp (.constant (.runit v))
      (.tensor (.constant (.ident v)) (.constant (.cap u))))
      (.constant (.assoc v u (u.dual s))))

theorem unbend_right :
    Unary s (w.tensor (u.dual s)) v w (v.tensor u)
      (fun (f : Matrix V.V (W.V × U.V) K) => (f ⊗ₖ (1 : Matrix U.V U.V K)) * openRight K W.V U.V) :=
  (Unary.input.tensorRight (.constant (.ident u))).pre
    (.comp (.comp (.constant (.assocInv w (u.dual s) u))
      (.tensor (.constant (.ident w)) (.constant (.cup u))))
      (.constant (.runitInv w)))


theorem bend_left_linear :
    (bend_left s u v w).linear = (Simple.Legal.adjunction (AllWords.legal b hb s) U V W).toLinearMap :=
  LinearMap.ext (fun _ => Subtype.ext rfl)

theorem unbend_left_linear :
    (unbend_left s u v w).linear = (Simple.Legal.adjunction (AllWords.legal b hb s) U V W).symm.toLinearMap :=
  LinearMap.ext (fun _ => Subtype.ext rfl)

theorem bend_right_entry (f : Maps W (Simple.tensor b hb V U)) (a : U.V) (c : V.V) (e : W.V) :
    ((bend_right s u v w).linear f).val c (e,a) = f.val (c,a) e := by
  let M : Matrix (V.V × U.V) W.V K := f.val
  change (closeRight K V.V U.V * (M ⊗ₖ (1 : Matrix U.V U.V K))) c (e,a) = M (c,a) e
  simp [Matrix.mul_apply,Fintype.sum_prod_type,closeRight_apply,Matrix.one_apply]

theorem unbend_right_entry (f : Maps (Simple.tensor b hb W (Simple.dual b hb s U)) V)
    (a : U.V) (c : V.V) (e : W.V) :
    ((unbend_right s u v w).linear f).val (c,a) e = f.val c (e,a) := by
  let M : Matrix V.V (W.V × U.V) K := f.val
  change ((M ⊗ₖ (1 : Matrix U.V U.V K)) * openRight K W.V U.V) (c,a) e = M c (e,a)
  simp [Matrix.mul_apply,Fintype.sum_prod_type,openRight_apply,Matrix.one_apply]

/-- The right bend and unbend are mutually inverse on Hom spaces. -/
def rightAdjunction : Maps W (Simple.tensor b hb V U) ≃ₗ[K]
    Maps (Simple.tensor b hb W (Simple.dual b hb s U)) V where
  toLinearMap := (bend_right s u v w).linear
  invFun := (unbend_right s u v w).linear
  left_inv f := by
    apply Subtype.ext
    ext ⟨c,a⟩ e
    exact (unbend_right_entry s u v w ((bend_right s u v w).linear f) a c e).trans
      (bend_right_entry s u v w f a c e)
  right_inv f := by
    apply Subtype.ext
    ext c ⟨e,a⟩
    exact (bend_right_entry s u v w ((unbend_right s u v w).linear f) a c e).trans
      (unbend_right_entry s u v w f a c e)

end Bend
end LeanK6.Divisibility.TensorContractions

