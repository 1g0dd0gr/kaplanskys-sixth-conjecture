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

public import LeanK6.TensorNorms.Filtrations.Form
public import LeanK6.Algebra.Double.Faithful

@[expose] public section

/-!
# Words of a braided fusion category K and norms on C = Rep(H)

In §6 an object of K is described by its image in Z(C) = Rep D(H), represented by a
`Letter`. The words are formed from the images Λ of the simple objects of K.
-/
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5100

namespace LeanK6.Power.Half.Double.Fus
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.Flag.TensorSlots
open scoped Kronecker

/-- The simple objects are the distinguished labels. Other labels can record
a specified presentation of an object, even when two objects have the same image. -/
structure Labels (S : Type) (X : Type*) where
  Index : Type 1
  obj : Index → X
  simple : S → Index

instance {S : Type} {X : Type*} : CoeFun (Labels S X) (fun _ => S → X) :=
  ⟨fun Λ i => Λ.obj (Λ.simple i)⟩

def Labels.ofSimple {S : Type} {X : Type*} (L : S → X) : Labels S X :=
  ⟨ULift.{1} S,fun i => L i.down,ULift.up⟩

section Labels
variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H]
    [Fintype ι] [DecidableEq ι] {t : Table ι}

/-- Words in the objects Λ of Rep D(H), which are the images of the simple objects of K. -/
inductive Form (b : Basis ι K H) (hb : Fits b t) {Sm : Type} (Λ : Labels Sm (Letter.{0} t (read b))) :
    Letter.{0} t (read b) → Type 1
  | named (i : Λ.Index) : Form b hb Λ (Λ.obj i)
  | unit : Form b hb Λ (Letter.empty b hb (read_valid b hb))
  | tensor {U V} (u : Form b hb Λ U) (v : Form b hb Λ V) :
      Form b hb Λ (Letter.tensor b hb (read_valid b hb) U V)
  | dual {U} (hs : Function.Involutive (HopfAlgebra.antipode K (A := H))) (u : Form b hb Λ U) :
      Form b hb Λ (State.contra b hb hs U)
  | sum {n : ℕ} {U : Fin n → Letter.{0} t (read b)} (u : ∀ i, Form b hb Λ (U i)) :
      Form b hb Λ (State.sumWord U)

abbrev Form.atom {b : Basis ι K H} {hb : Fits b t} {Sm : Type}
    {Λ : Labels Sm (Letter.{0} t (read b))} (i : Sm) : Form b hb Λ (Λ i) :=
  .named (Λ.simple i)

/-- Dominance of F gives an epimorphism `onto` in C from a word to the left regular
module, with `point` mapping to 1. -/
class Dominant (b : Basis ι K H) (hb : Fits b t) {Sm : Type}
    (Λ : Labels Sm (Letter.{0} t (read b))) where
  letter : Letter.{0} t (read b)
  form : Form b hb Λ letter
  onto : Matrix ι letter.V K
  onto_good : State.good letter.R (Faithful.L b hb) onto
  point : letter.V → K
  point_unit : onto *ᵥ point = fun j => (t.unitCoeff j : K)

/-- The object of the word in `Dominant`. -/
abbrev Dominant.word (b : Basis ι K H) (hb : Fits b t) {Sm : Type}
    (Λ : Labels Sm (Letter.{0} t (read b))) [Dominant b hb Λ] : Letter.{0} t (read b) :=
  Dominant.letter (b := b) (hb := hb) (Λ := Λ)

end Labels

variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι}



structure Forgotten (b : Basis ι (Local p) H) (hb : Fits b t) {Sm : Type} (Λ : Labels Sm (Letter.{0} t (read b))) where
  gauge : ∀ {U V}, Form b hb Λ U → Form b hb Λ V → arrows U.R V.R → WithTop ℝ
  norm : ∀ {U V} (u : Form b hb Λ U) (v : Form b hb Λ V), IsNorm (ν p) (gauge u v)
  C : ℝ
  nonneg : 0 ≤ C
  gap : ∀ {U V} (u : Form b hb Λ U) (v : Form b hb Λ V)
    (e : arrows V.R U.R ≃ₗ[(Local p)] Dual (Local p) (arrows U.R V.R)),
    (∀ f g, e f g = Matrix.trace (f.val * g.val)) →
    PairingGap (ν p) (gauge u v) (gauge v u) e C
  comp : ∀ {U V W} (u : Form b hb Λ U) (v : Form b hb Λ V) (w : Form b hb Λ W)
    (g : arrows V.R W.R) (f : arrows U.R V.R),
    gauge v w g + gauge u v f ≤ gauge u w ⟨g.val * f.val,arrows.comp g.property f.property⟩
  tensor : ∀ {U V W Z} (u : Form b hb Λ U) (v : Form b hb Λ V)
    (w : Form b hb Λ W) (z : Form b hb Λ Z) (f : arrows U.R V.R) (g : arrows W.R Z.R),
    gauge (u.tensor w) (v.tensor z)
      ⟨f.val ⊗ₖ g.val,arrows.tensor (read_valid b hb) f.property g.property⟩ =
    gauge u v f + gauge w z g
  unit : gauge .unit .unit ⟨1,arrows.ident _⟩ = 0

namespace Forgotten

variable {b : Basis ι (Local p) H} {hb : Fits b t} {Sm : Type} {Λ : Labels Sm (LeanK6.Power.Half.Double.Letter.{0} t (read b))} (M : Forgotten b hb Λ)
    {U V W Z : Letter.{0} t (read b)}

def Support (u : Form b hb Λ U) (v : Form b hb Λ V) (f : Matrix V.V U.V (Local p)) : Prop :=
  ∃ h : f ∈ arrows U.R V.R, 0 ≤ M.gauge u v ⟨f,h⟩

theorem Support.val {u : Form b hb Λ U} {v : Form b hb Λ V} {f : Matrix V.V U.V (Local p)}
    {M : Forgotten b hb Λ} (h : M.Support u v f) (hf : f ∈ arrows U.R V.R) :
    0 ≤ M.gauge u v ⟨f,hf⟩ := by
  obtain ⟨_,h⟩ := h
  exact h

theorem Support.maps {u : Form b hb Λ U} {v : Form b hb Λ V} {f : Matrix V.V U.V (Local p)}
    {M : Forgotten b hb Λ} (h : M.Support u v f) : f ∈ arrows U.R V.R := h.choose

structure Ribbon (M : Forgotten b hb Λ)
    (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))) : Prop where
  ident : ∀ {U} (u : Form b hb Λ U), M.Support u u 1
  inc : ∀ {n} {U : Fin n → Letter.{0} t (read b)} (u : ∀ i, Form b hb Λ (U i)) (i),
    M.Support (u i) (.sum u) (insertCell U i)
  proj : ∀ {n} {U : Fin n → Letter.{0} t (read b)} (u : ∀ i, Form b hb Λ (U i)) (i),
    M.Support (.sum u) (u i) (removeCell U i)
  assoc : ∀ {U V W} (u : Form b hb Λ U) (v : Form b hb Λ V) (w : Form b hb Λ W),
    M.Support ((u.tensor v).tensor w) (u.tensor (v.tensor w))
        (perm (Local p) (Equiv.prodAssoc U.V V.V W.V)) ∧
    M.Support (u.tensor (v.tensor w)) ((u.tensor v).tensor w)
        (perm (Local p) (Equiv.prodAssoc U.V V.V W.V).symm)
  lunit : ∀ {U} (u : Form b hb Λ U),
    M.Support (.tensor .unit u) u (perm (Local p) (Equiv.punitProd U.V)) ∧
    M.Support u (.tensor .unit u) (perm (Local p) (Equiv.punitProd U.V).symm)
  runit : ∀ {U} (u : Form b hb Λ U),
    M.Support (u.tensor .unit) u (perm (Local p) (Equiv.prodPUnit U.V)) ∧
    M.Support u (u.tensor .unit) (perm (Local p) (Equiv.prodPUnit U.V).symm)
  dunit : M.Support (.dual hs .unit) .unit (1 : Matrix Unit Unit (Local p)) ∧ M.Support .unit (.dual hs .unit) (1 : Matrix Unit Unit (Local p))
  reverse : ∀ {U V} (u : Form b hb Λ U) (v : Form b hb Λ V),
    M.Support ((u.tensor v).dual hs) ((v.dual hs).tensor (u.dual hs))
        (perm (Local p) (Equiv.prodComm U.V V.V)) ∧
    M.Support ((v.dual hs).tensor (u.dual hs)) ((u.tensor v).dual hs)
        (perm (Local p) (Equiv.prodComm U.V V.V).symm)
  pivot : ∀ {U} (u : Form b hb Λ U),
    M.Support u ((u.dual hs).dual hs) (1 : Matrix U.V U.V (Local p)) ∧ M.Support ((u.dual hs).dual hs) u (1 : Matrix U.V U.V (Local p))
  braid : ∀ {U V} (u : Form b hb Λ U) (v : Form b hb Λ V),
    M.Support (u.tensor v) (v.tensor u) (cross U.A V.R)
  unbraid : ∀ {U V} (u : Form b hb Λ U) (v : Form b hb Λ V),
    M.Support (v.tensor u) (u.tensor v) (inverseCross U.A V.R (antipode (read b)))
  cup : ∀ {U} (u : Form b hb Λ U),
    M.Support .unit ((u.dual hs).tensor u) (Duality.cup (Local p) U.V)
  cupLeft : ∀ {U} (u : Form b hb Λ U),
    M.Support .unit (u.tensor (u.dual hs)) (Duality.cup (Local p) U.V)
  capLeft : ∀ {U} (u : Form b hb Λ U),
    M.Support ((u.dual hs).tensor u) .unit (Duality.cap (Local p) U.V)
  cap : ∀ {U} (u : Form b hb Λ U),
    M.Support (u.tensor (u.dual hs)) .unit (Duality.cap (Local p) U.V)

end Forgotten
end LeanK6.Power.Half.Double.Fus
