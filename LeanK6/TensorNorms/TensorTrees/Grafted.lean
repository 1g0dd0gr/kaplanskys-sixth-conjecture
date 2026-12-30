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

public import LeanK6.TensorNorms.TensorTrees.Product
public import LeanK6.TensorNorms.TensorTrees.Components

/-! # Components of a tensor product of morphisms -/
@[expose] public section
noncomputable section
namespace LeanK6.Tree.Frame
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Simple
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local implicit_reducible] Letter.tensor Copies.product Copies.family
set_option maxHeartbeats 140000

variable {S K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} {hb : Fits b t} [Fintype S] [DecidableEq S]
    {L : S → Letter.{0} t (read b)} {X Y Z W : Letter.{0} t (read b)}
    {A B A' B' : Copies S} {m : S → S → S → ℕ}
    (C : Family L) (D : ∀ a c, Frame (Copies.family (m a c)) L (tensor b hb (L a) (L c)))
    (P : Frame A L X) (Q : Frame B L Y) (P' : Frame A' L Z) (Q' : Frame B' L W)
    {f : Matrix Z.V X.V K} {g : Matrix W.V Y.V K}

theorem graft_part (d a c a' c' : S) (i : A'.I a') (j : B'.I c') (k : Fin (m a' c' d))
    (r : A.I a) (s : B.I c) (l : Fin (m a c d)) :
    (graft D P Q C).part (graft D P' Q' C) (f ⊗ₖ g) d ⟨a',c',i,j,k⟩ ⟨a,c,r,s,l⟩ =
    row D a' c' d k * (((P'.p a' i * f * P.u a r) ⊗ₖ (Q'.p c' j * g * Q.u c s)) *
      col D a c d l) := by
  change row D a' c' d k * (P'.p a' i ⊗ₖ Q'.p c' j) * (f ⊗ₖ g) *
    ((P.u a r ⊗ₖ Q.u c s) * col D a c d l) = _
  simp only [mul_kronecker_mul,Matrix.mul_assoc]

theorem graft_left (hf : f ∈ Maps X Z)
    (d a c a' c' : S) (ha : a ≠ a') (i : A'.I a') (j : B'.I c') (k : Fin (m a' c' d))
    (r : A.I a) (s : B.I c) (l : Fin (m a c d)) :
    (graft D P Q C).part (graft D P' Q' C) (f ⊗ₖ g) d ⟨a',c',i,j,k⟩ ⟨a,c,r,s,l⟩ = 0 := by
  have hz := C.off a a' ha _ (Maps.comp (Maps.comp (P'.hp a' i) hf) (P.hu a r))
  rw [graft_part,hz,zero_kronecker,Matrix.zero_mul,Matrix.mul_zero]

theorem graft_right (hg : g ∈ Maps Y W)
    (d a c a' c' : S) (hc : c ≠ c') (i : A'.I a') (j : B'.I c') (k : Fin (m a' c' d))
    (r : A.I a) (s : B.I c) (l : Fin (m a c d)) :
    (graft D P Q C).part (graft D P' Q' C) (f ⊗ₖ g) d ⟨a',c',i,j,k⟩ ⟨a,c,r,s,l⟩ = 0 := by
  have hz := C.off c c' hc _ (Maps.comp (Maps.comp (Q'.hp c' j) hg) (Q.hu c s))
  rw [graft_part,hz,kronecker_zero,Matrix.zero_mul,Matrix.mul_zero]

end LeanK6.Tree.Frame
