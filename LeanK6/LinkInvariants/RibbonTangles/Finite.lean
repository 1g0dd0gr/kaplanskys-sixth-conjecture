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

public import LeanK6.TensorNorms.WordNorms.Central
public import LeanK6.InvariantTensors.Contractions.Assemble

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The structural tensors of §5.2 in independent Hom-space bases

Each color records the two oriented words, including the duals and their order. The
two bases in a trace pairing are entirely independent. The only structural tensor
carrying the factor `N²` is the inverse pairing.
-/

noncomputable section
namespace LeanK6.Ribbon
open LeanK6.GroundField LeanK6.IntegralTensors.Orbit LeanK6.Power.Half
open LeanK6.Power.Half.Double LeanK6.Flag.TensorSlots Module Matrix
open scoped Kronecker

variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H]
    [Fintype ι] [DecidableEq ι] {t : Table ι}

structure Color (b : Basis ι K H) (hb : Fits b t) where
  X : Letter.{0} t (read b)
  Y : Letter.{0} t (read b)
  u : Form b hb X
  v : Form b hb Y
  d : ℕ
  B : Basis (Fin d) K (Maps X Y)

variable {b : Basis ι K H} {hb : Fits b t}
    (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))

/-- The admissible nullary operations on words. No additional changes of
basis between an atom and its dual are allowed as coupons. -/
inductive Free : ∀ {U V : Letter.{0} t (read b)},
    Form b hb U → Form b hb V → Matrix V.V U.V K → Prop
  | ident {U} (u : Form b hb U) : Free u u 1
  | inc {n} {U : Fin n → Letter.{0} t (read b)} (u : ∀ i, Form b hb (U i)) (i) :
      Free (u i) (.sum u) (insertCell U i)
  | proj {n} {U : Fin n → Letter.{0} t (read b)} (u : ∀ i, Form b hb (U i)) (i) :
      Free (.sum u) (u i) (removeCell U i)
  | assoc {U V W} (u : Form b hb U) (v : Form b hb V) (w : Form b hb W) :
      Free ((u.tensor v).tensor w) (u.tensor (v.tensor w))
        (perm K (Equiv.prodAssoc U.V V.V W.V))
  | assocInv {U V W} (u : Form b hb U) (v : Form b hb V) (w : Form b hb W) :
      Free (u.tensor (v.tensor w)) ((u.tensor v).tensor w)
        (perm K (Equiv.prodAssoc U.V V.V W.V).symm)
  | lunit {U} (u : Form b hb U) :
      Free (.tensor .unit u) u (perm K (Equiv.punitProd U.V))
  | lunitInv {U} (u : Form b hb U) :
      Free u (.tensor .unit u) (perm K (Equiv.punitProd U.V).symm)
  | runit {U} (u : Form b hb U) :
      Free (u.tensor .unit) u (perm K (Equiv.prodPUnit U.V))
  | runitInv {U} (u : Form b hb U) :
      Free u (u.tensor .unit) (perm K (Equiv.prodPUnit U.V).symm)
  | dunit : Free (.dual hs .unit) .unit (1 : Matrix Unit Unit K)
  | dunitInv : Free .unit (.dual hs .unit) (1 : Matrix Unit Unit K)
  | reverse {U V} (u : Form b hb U) (v : Form b hb V) :
      Free ((u.tensor v).dual hs) ((v.dual hs).tensor (u.dual hs))
        (perm K (Equiv.prodComm U.V V.V))
  | reverseInv {U V} (u : Form b hb U) (v : Form b hb V) :
      Free ((v.dual hs).tensor (u.dual hs)) ((u.tensor v).dual hs)
        (perm K (Equiv.prodComm U.V V.V).symm)
  | pivot {U} (u : Form b hb U) : Free u ((u.dual hs).dual hs) (1 : Matrix U.V U.V K)
  | pivotInv {U} (u : Form b hb U) : Free ((u.dual hs).dual hs) u (1 : Matrix U.V U.V K)
  | braid {U V} (u : Form b hb U) (v : Form b hb V) :
      Free (u.tensor v) (v.tensor u) (cross U.A V.R)
  | unbraid {U V} (u : Form b hb U) (v : Form b hb V) :
      Free (v.tensor u) (u.tensor v) (inverseCross U.A V.R (antipode (read b)))
  | cup {U} (u : Form b hb U) :
      Free .unit ((u.dual hs).tensor u) (Duality.cup K U.V)
  | cupLeft {U} (u : Form b hb U) :
      Free .unit (u.tensor (u.dual hs)) (Duality.cup K U.V)
  | capLeft {U} (u : Form b hb U) :
      Free ((u.dual hs).tensor u) .unit (Duality.cap K U.V)
  | cap {U} (u : Form b hb U) :
      Free (u.tensor (u.dual hs)) .unit (Duality.cap K U.V)

def color {U V} (u : Form b hb U) (v : Form b hb V) {m : ℕ}
    (A : Basis (Fin m) K (Maps U V)) : Color b hb := ⟨U,V,u,v,m,A⟩

/-- Structural tensors and the two pairings, in the given bases. -/
inductive Finite (N : ℕ) : (s t : List (Color b hb)) →
    (WordIndex Color.d t → WordIndex Color.d s → K) → Prop
  | constant {U V} (u : Form b hb U) (v : Form b hb V)
      (f : Matrix V.V U.V K) (hf : f ∈ Maps U V) (hfree : Free hs u v f)
      {m} (B : Basis (Fin m) K (Maps U V)) :
      Finite N [] [color u v B] (fun x _ => B.repr ⟨f,hf⟩ (x 0))
  | comp {U V W} (u : Form b hb U) (v : Form b hb V) (w : Form b hb W)
      {i j k} (A : Basis (Fin i) K (Maps V W)) (B : Basis (Fin j) K (Maps U V))
      (C : Basis (Fin k) K (Maps U W)) :
      Finite N [color v w A,color u v B] [color u w C]
        (fun x y => C.repr ⟨(A (y 0)).val * (B (y 1)).val,
          Maps.comp (A (y 0)).property (B (y 1)).property⟩ (x 0))
  | tensor {U V W Z} (u : Form b hb U) (v : Form b hb V) (w : Form b hb W) (z : Form b hb Z)
      {i j k} (A : Basis (Fin i) K (Maps U V)) (B : Basis (Fin j) K (Maps W Z))
      (C : Basis (Fin k) K (Maps (Letter.tensor b hb (read_valid b hb) U W)
        (Letter.tensor b hb (read_valid b hb) V Z))) :
      Finite N [color u v A,color w z B] [color (u.tensor w) (v.tensor z) C]
        (fun x y => C.repr ⟨(A (y 0)).val ⊗ₖ (B (y 1)).val,
          Maps.tensor b hb (A (y 0)).property (B (y 1)).property⟩ (x 0))
  | pair {U V} (u : Form b hb U) (v : Form b hb V) {i j}
      (A : Basis (Fin i) K (Maps U V)) (B : Basis (Fin j) K (Maps V U)) :
      Finite N [color u v A,color v u B] []
        (fun _ y => Matrix.trace ((B (y 1)).val * (A (y 0)).val))
  | inverse {U V} (u : Form b hb U) (v : Form b hb V) {i j}
      (A : Basis (Fin i) K (Maps U V)) (B : Basis (Fin j) K (Maps V U))
      (e : Maps V U ≃ₗ[K] Dual K (Maps U V))
      (he : ∀ g f, e g f = Matrix.trace (g.val * f.val)) :
      Finite N [] [color u v A,color v u B]
        (fun x _ => (N : K)^2 * B.repr (e.symm (A.coord (x 0))) (x 1))

variable {I J : Type*}

/-- Transfer a multi-index to the original system of colors. On the
concrete arities above this computes at the indicated position. -/
def ofMap (C : I → Color b hb) : (s : List I) →
    WordIndex Color.d (s.map C) → WordIndex (fun i => (C i).d) s
  | [], _ => fun i => i.elim0
  | _ :: s, x => Fin.cases (x (0 : Fin ((s.map C).length + 1))) (ofMap C s fun i => x i.succ)

def System (N : ℕ) (C : I → Color b hb) (s t : J → List I)
    (a : Coefficient (fun i => (C i).d) s t → K) : Prop :=
  ∀ j, Finite hs N ((s j).map C) ((t j).map C)
    (fun x y => a ⟨j,ofMap C (t j) x,ofMap C (s j) y⟩)

end LeanK6.Ribbon
