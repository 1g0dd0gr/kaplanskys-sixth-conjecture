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

public import LeanK6.TensorNorms.TensorWords.Model
public import LeanK6.TensorNorms.TensorWords.Hom

/-! # The norm on a general word, evaluated on its simple-word model -/
@[expose] public section
noncomputable section
namespace LeanK6.AllWords
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Module
open LeanK6.Exhaust LeanK6.Ultra LeanK6.Orthogonal
open scoped Kronecker

set_option maxHeartbeats 750000
set_option maxRecDepth 5000

variable {p : ℕ} [Fact p.Prime] {S H ι : Type} [Ring H] [HopfAlgebra (Local p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι}
    {b : Basis ι (Local p) H} {hb : Fits b t}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
    {L : S → Letter.{0} t (read b)} {N : ℕ}

local notation "K" => Local p
local notation "O" => W.obj hs L hb

attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
  LeanK6.Flag.TensorSlots.State.sumWord
open LeanK6.Simple
variable {X Y Z T : Letter.{0} t (read b)}


theorem changeMap_tensor (u : Model hb hs L X) (v : Model hb hs L Y)
    (w : Model hb hs L Z) (z : Model hb hs L T) (f : Maps X Y) (g : Maps Z T) :
    (changeMap u.e v.e f).val ⊗ₖ (changeMap w.e z.e g).val =
    (changeMap (u.tensor w).e (v.tensor z).e
      ⟨f.val ⊗ₖ g.val,Maps.tensor b hb f.property g.property⟩).val := by
  change (v.e.f * f.val * u.e.g) ⊗ₖ (z.e.f * g.val * w.e.g) =
    (v.e.f ⊗ₖ z.e.f) * (f.val ⊗ₖ g.val) * (u.e.g ⊗ₖ w.e.g)
  rw [Matrix.mul_kronecker_mul,Matrix.mul_kronecker_mul]

namespace System
variable [Fintype S] (M : System b hb hs L N) (A : Family L)
local notation "I" => Model.interpret hs A

def extend : Central b hb N where
  hN := M.hN
  r u v := M.r (I u).word (I v).word ∘ changeMap (I u).e (I v).e
  norm u v := (M.norm (I u).word (I v).word).pullback
    (changeMap (I u).e (I v).e).toLinearMap (changeMap (I u).e (I v).e).injective
  gap u v := change_gap (I u).e (I v).e (fun x r h => local_spherical p x r h)
    (ν_surjective p) (M.norm _ _) (M.gap _ _)
  comp u v w g f := by
    exact (M.comp (I u).word (I v).word (I w).word
      (changeMap (I v).e (I w).e g) (changeMap (I u).e (I v).e f)).trans
        (le_of_eq (congrArg (M.r (I u).word (I w).word)
          (Subtype.ext (changeMap_comp (I u).e (I v).e (I w).e g f))))
  tensor u v w z f g := by
    exact (M.tensor (I u).word (I v).word (I w).word (I z).word
      (changeMap (I u).e (I v).e f) (changeMap (I w).e (I z).e g)).trans
        (le_of_eq (congrArg (M.r ((I u).word.tensor (I w).word) ((I v).word.tensor (I z).word))
          (Subtype.ext (changeMap_tensor (I u) (I v) (I w) (I z) f g))))

/-- A commuting square with the corresponding structural map on simple words
both proves equivariance and transfers its lower bound. -/
theorem transfer {u : Form b hb X} {v : Form b hb Y} {f : Matrix Y.V X.V K}
    {g : Matrix (O (I v).word).V (O (I u).word).V K}
    (hg : M.Support (I u).word (I v).word g)
    (comm : (I v).e.f * f = g * (I u).e.f) :
    (M.extend A).Support u v f := by
  obtain ⟨h,g0⟩ := hg
  have hf : f ∈ Maps X Y := by
    have e := congrArg ((I v).e.g * ·) comm
    erw [← Matrix.mul_assoc,(I v).e.gf,Matrix.one_mul] at e
    rw [e]
    exact Maps.comp (I v).e.hg (Maps.comp h (I u).e.hf)
  have e : changeMap (I u).e (I v).e ⟨f,hf⟩ = ⟨g,h⟩ := by
    apply Subtype.ext
    change (I v).e.f * f * (I u).e.g = g
    erw [comm,Matrix.mul_assoc,(I u).e.fg,Matrix.mul_one]
  refine ⟨hf,?_⟩
  change 0 ≤ M.r _ _ (changeMap (I u).e (I v).e ⟨f,hf⟩)
  rwa [e]

end System
end LeanK6.AllWords
