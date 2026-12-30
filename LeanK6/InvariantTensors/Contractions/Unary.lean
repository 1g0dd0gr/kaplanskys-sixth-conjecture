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

public import LeanK6.InvariantTensors.Contractions.Bend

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


variable {s : Function.Involutive (HopfAlgebra.antipode K (A := H))} {x : Form b hb X} {y : Form b hb Y}
    {u : Form b hb U} {v : Form b hb V} {w : Form b hb W} {z : Form b hb Z}
    {F : Matrix Y.V X.V K → Matrix V.V U.V K}

variable {J : Type} [Ring J] [HopfAlgebra K J] {n : ℕ}
    {d : Fin n → ℕ} [CharZero K] [∀ i, NeZero (d i)]
    {T : Crossing K J} {hs : Function.Involutive (HopfAlgebra.antipode K (A := J))}

open LeanK6.Ribbon.Signed
section Insert
variable {ρ : J ≃ₐ[K] SplitAlg K d} {A B C : Signed ρ T hs}

theorem insert_left {P : Matrix B.V A.V K} {q : Matrix C.V Unit K}
    (h : Arrow A B P) (k : Arrow Signed.unit C q) :
    ∃ M, Arrow A (C.tensor B) M ∧
      ∀ z : Matrix A.V Unit K, M * z = tall q (P * z) := by
  refine ⟨_,(Arrow.leftInv A).trans (k.pair h),fun z => ?_⟩
  rw [Matrix.mul_assoc,tall_left',tall_mul,Matrix.mul_one]

theorem insert_right {P : Matrix B.V A.V K} {q : Matrix C.V Unit K}
    (h : Arrow A B P) (k : Arrow Signed.unit C q) :
    ∃ M, Arrow A (B.tensor C) M ∧
      ∀ z : Matrix A.V Unit K, M * z = tall (P * z) q := by
  refine ⟨_,(Arrow.rightInv A).trans (h.pair k),fun z => ?_⟩
  have hz : Rep.shift K (Equiv.prodPUnit A.V).symm * z = tall z 1 := by
    ext ⟨x,i⟩ j
    rw [Rep.shift_mul]
    exact (mul_one _).symm
  rw [Matrix.mul_assoc,hz,tall_mul,Matrix.mul_one]

end Insert

variable (r : Realization t (read b) J) (ρ : J ≃ₐ[K] SplitAlg K d)

theorem Plain.arrow {g : Matrix V.V U.V K} (p : Plain s u v g) :
    Arrow (r.word ρ u) (r.word ρ v) g := by
  refine ⟨(r.encode U V ⟨g,p.maps⟩).property,?_⟩
  change (r.frame ρ u).front.Map (r.frame ρ v).front g
  induction p with
  | constant h => exact r.realized ρ h
  | comp _ _ hg hf => exact hf.trans hg
  | tensor _ _ hf hg => exact hf.prod hg

theorem Plain.point {g : Matrix V.V U.V K} (p : Plain s u v g) :
    Arrow Signed.unit ((r.word ρ u).wire (r.word ρ v)) (Rep.column g) :=
  Signed.point _ _ (p.arrow r ρ).hom (p.arrow r ρ).diagram

/-- The cable diagram representing a unary operation on Hom spaces acts on invariant
columns by the given matrix expression. -/
theorem Unary.realized (p : Unary s x y u v F) :
    ∃ M, Arrow ((r.word ρ x).wire (r.word ρ y)) ((r.word ρ u).wire (r.word ρ v)) M ∧
      ∀ f : Maps X Y, M * Rep.column f.val = Rep.column (F f.val) := by
  induction p with
  | input => exact ⟨_, Arrow.ident _, fun _ => Matrix.one_mul _⟩
  | @post U V W u v w F g p q ih =>
    obtain ⟨M,hM,hm⟩ := ih
    obtain ⟨N,hN,hn⟩ := insert_left hM (q.point r ρ)
    refine ⟨_,hN.trans (Signed.compose (r.word ρ u) (r.word ρ v) (r.word ρ w)),fun f => ?_⟩
    rw [Matrix.mul_assoc,hn,hm]
    exact Signed.composition_columns (r.word ρ u) (r.word ρ v) (r.word ρ w)
      g (F f.val) (q.arrow r ρ).hom
  | @pre U V W u v w F g p q ih =>
    obtain ⟨M,hM,hm⟩ := ih
    obtain ⟨N,hN,hn⟩ := insert_right hM (q.point r ρ)
    refine ⟨_,hN.trans (Signed.compose (r.word ρ w) (r.word ρ u) (r.word ρ v)),fun f => ?_⟩
    rw [Matrix.mul_assoc,hn,hm]
    exact Signed.composition_columns (r.word ρ w) (r.word ρ u) (r.word ρ v)
      (F f.val) g
      (r.encode U V ⟨_,p.maps f.property⟩).property
  | @tensorLeft U V W Z u v w z F g p q ih =>
    obtain ⟨M,hM,hm⟩ := ih
    obtain ⟨N,hN,hn⟩ := insert_left hM (q.point r ρ)
    refine ⟨_,hN.trans (r.tensor_arrow ρ w z u v),fun f => ?_⟩
    rw [Matrix.mul_assoc,hn,hm]
    exact Signed.product_columns (r.word ρ w) (r.word ρ z) (r.word ρ u) (r.word ρ v)
      g (F f.val) (q.arrow r ρ).hom
  | @tensorRight U V W Z u v w z F g p q ih =>
    obtain ⟨M,hM,hm⟩ := ih
    obtain ⟨N,hN,hn⟩ := insert_right hM (q.point r ρ)
    refine ⟨_,hN.trans (r.tensor_arrow ρ u v w z),fun f => ?_⟩
    rw [Matrix.mul_assoc,hn,hm]
    exact Signed.product_columns (r.word ρ u) (r.word ρ v) (r.word ρ w) (r.word ρ z)
      (F f.val) g
      (r.encode U V ⟨_,p.maps f.property⟩).property

attribute [local implicit_reducible] Pack.bundle

/-- Remove the terminal unit on each side of a unary vertex. -/
theorem unary_diagram {ρ : J ≃ₐ[K] SplitAlg K d} {I : Type*} {m : I → ℕ}
    {L : Integral K J} (A : ∀ i, Cable ρ T hs L (m i)) (i j : I)
    {M : Matrix (A j).X.V (A i).X.V K} (h : Arrow (A i).X (A j).X M) :
    Pack.drawn A [i] [j] (fun y x =>
      ((A j).row (y 0) * (M * (A i).col (x 0))) () ()) := by
  refine ⟨_,((Arrow.right (A i).X).trans h).trans (Arrow.rightInv (A j).X),?_⟩
  funext y x
  rw [Pack.values,← Matrix.mul_assoc (Pack.row A [j] y),Pack.one_out,Matrix.mul_assoc,
    Matrix.mul_assoc,Pack.one_in]

/-- The original finite list of generators together with all one-variable
Hom operations, in particular the duality isomorphisms listed in §5.1. -/
inductive Operation (s : Function.Involutive (HopfAlgebra.antipode K (A := H))) (N : ℕ) :
    (l m : List (Color b hb)) → (WordIndex Color.d m → WordIndex Color.d l → K) → Prop
  | basic {l m G} : Ribbon.Finite s N l m G → Operation s N l m G
  | unary {X Y U V : Letter.{0} t (read b)} {x : Form b hb X} {y : Form b hb Y}
      {u : Form b hb U} {v : Form b hb V} {F} (h : Unary s x y u v F)
      {i j} (A : Basis (Fin i) K (Maps X Y)) (B : Basis (Fin j) K (Maps U V)) :
      Operation s N [color x y A] [color u v B]
        (fun a c => B.repr (h.linear (A (c 0))) (a 0))

variable {N : ℕ} (L : Integral K J)

/-- Realize *each* listed operation without extra coupons.  Only the
two-output inverse pairing contributes a factor N². -/
theorem Operation.drawn [Module.Finite K J]
    {l m : List (Color b hb)} {G} (h : Operation s N l m G) :
    m.length ≤ 2 ∧ ∃ F, Pack.drawn (r.cable ρ L) l m F ∧
      ∀ a c, G a c = ((N : K)^2)^(if m.length = 2 then 1 else 0 : ℕ) * F a c := by
  cases h with
  | basic p => exact r.structural ρ L s N p
  | @unary X Y U V x y u v F p i j A B =>
    obtain ⟨M,hM,hcols⟩ := p.realized r ρ
    refine ⟨by simp,_,unary_diagram _ (color x y A) (color u v B) hM,fun a c => ?_⟩
    have h := r.read_out ρ L u v B (a 0) (F (A (c 0)).val) (p.maps (A (c 0)).property)
    rw [← hcols (A (c 0))] at h
    simpa [Realization.cable,Cable.wire,Realization.basis,Realization.encode,color,Unary.linear] using h.symm

variable {I O : Type*} {C : I → Color b hb} {l m : O → List I}
    {a : Coefficient (fun i => (C i).d) l m → K}

/-- The vertex condition of §5.1, allowing arbitrary bases for all the Hom
spaces.  The output and input are ordered lists of Hom colors. -/
def Operations (s : Function.Involutive (HopfAlgebra.antipode K (A := H))) (N : ℕ)
    (C : I → Color b hb) (l m : O → List I)
    (a : Coefficient (fun i => (C i).d) l m → K) : Prop :=
  ∀ j, Operation s N ((l j).map C) ((m j).map C)
    (fun x y => a ⟨j,ofMap C (m j) x,ofMap C (l j) y⟩)

theorem Operations.vertices [Module.Finite K J] (h : Operations s N C l m a) :
    Vertices N (Pack.drawn (r.cable ρ L)) C l m a := by
  intro j
  obtain ⟨ht,F,hF,hval⟩ := (h j).drawn r ρ L
  rw [List.length_map] at ht
  refine ⟨ht,F,hF,fun x y => ?_⟩
  simpa only [ofMap_promote,List.length_map] using
    hval (promote Color.d C (m j) x) (promote Color.d C (l j) y)

end LeanK6.Divisibility.TensorContractions
