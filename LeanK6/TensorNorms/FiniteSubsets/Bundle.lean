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

public import LeanK6.LinkInvariants.RibbonTangles.Finite
public import LeanK6.InvariantTensors.TensorOrbits.FiniteBase
public import LeanK6.TensorNorms.FiniteSubsets.Countable

/-! # Every finite part of the countable system has common lattice bases -/
@[expose] public section
noncomputable section
namespace LeanK6.Exhaust
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.IntegralTensors.Orbit LeanK6.Ribbon Module Matrix

variable {I : Type} {K : Type} [Field K]

structure Change (m : ℕ) (K : Type) [Field K] where
  mat : Bool → Matrix (Fin m) (Fin m) K
  inv : ∀ b, mat b * mat (!b) = 1

def Change.id (m : ℕ) (K : Type) [Field K] : Change m K :=
  ⟨fun _ => 1,fun _ => Matrix.one_mul _⟩

def Change.equiv {m : ℕ} (g : Change m K) : (Fin m → K) ≃ₗ[K] (Fin m → K) :=
  LinearEquiv.ofLinearMap (g.mat true).mulVecLin (g.mat false).mulVecLin
    (by rw [← Matrix.mulVecLin_mul,show g.mat true * g.mat false = 1 from g.inv true,
      Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul,show g.mat false * g.mat true = 1 from g.inv false,
      Matrix.mulVecLin_one])

def restrict (d : I → ℕ) (T : Finset I) (g : ∀ i, Change (d i) K) :
    GaugeIndex (fun i : T => d i.val) → K :=
  fun a => (g a.1.val).mat a.2.1 a.2.2.1 a.2.2.2

theorem extend (d : I → ℕ) (T : Finset I)
    (u : GaugeIndex (fun i : T => d i.val) → K)
    (hu : IsGauge (fun i : T => d i.val) u) :
    ∃ g, restrict d T g = u := by
  classical
  let v (i : T) : Change (d i.val) K :=
    ⟨fun b => matrixAt _ u i b,hu i⟩
  refine ⟨fun i => if h : i ∈ T then v ⟨i,h⟩ else Change.id (d i) K,?_⟩
  funext ⟨⟨i,h⟩,b,j,l⟩
  simp only [restrict,dite_eq_left h]
  rfl

variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Ring H] [HopfAlgebra (PadicAlgCl p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (PadicAlgCl p) H}
    {hb : Fits b t} (hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H)))
    (N : ℕ) (C : I → Color b hb)

abbrev dim (i : I) := (C i).d
abbrev Env := ∀ i, Change (dim C i) (PadicAlgCl p)

structure Port (T : Finset I) where
  src : List T
  tgt : List T
  coef : WordIndex (fun i : T => dim C i.val) tgt →
    WordIndex (fun i : T => dim C i.val) src → PadicAlgCl p
  valid : Ribbon.Finite hs N (src.map (fun i => C i.val)) (tgt.map (fun i => C i.val))
    (fun x y => coef (ofMap (fun i : T => C i.val) tgt x) (ofMap (fun i : T => C i.val) src y))

variable {hs N C}

def Port.Integral {T : Finset I} (q : Port hs N C T) (g : Env C) : Prop :=
  let d := fun i : T => dim C i.val
  let u := restrict (dim C) T g
  ∀ x y, (wordAction d q.tgt (fun i => matrixAt d u i true) * Matrix.of q.coef *
    wordAction d q.src (fun i => matrixAt d u i false)) x y ∈ integers p

variable (hs N C)

def tests : Set (Env C → Prop) :=
  {r | ∃ S : Finset I, ∀ T : Finset I, S ⊆ T →
      ∃ q : Port hs N C T, ∀ g, q.Integral g → r g}

/-- This is the conclusion needed from the complete contractions in §5.2
for arbitrary finite index sets. -/
def AllContractions : Prop :=
  ∀ {A J : Type} [Fintype A] [Fintype J] (L : A → Color b hb) (s t : J → List A)
    (a : Coefficient (fun i => (L i).d) s t → PadicAlgCl p),
    System hs N L s t a → Diagrams (fun i => (L i).d) s t p a

variable {hs N C}

theorem realize_ports (h : AllContractions (b := b) (hb := hb) hs N) (T : Finset I)
    {J : Type} [Fintype J] (q : J → Port hs N C T) :
    ∃ g, ∀ j, (q j).Integral g := by
  let L : T → Color b hb := fun i => C i.val
  let s := fun j => (q j).src
  let r := fun j => (q j).tgt
  let d := fun i : T => dim C i.val
  let a : Coefficient d s r → PadicAlgCl p := fun x => (q x.1).coef x.2.1 x.2.2
  have hs' : System hs N L s r a := fun j => (q j).valid
  obtain ⟨u,hu,hi⟩ := finite_gauge d s r p a (h L s r a hs')
  obtain ⟨g,hg⟩ := extend (dim C) T u hu
  refine ⟨g,fun j => ?_⟩
  unfold Port.Integral
  dsimp only
  rw [hg]
  intro x y
  have he := congrArg (fun M => M x y) (transformed_layer d s r a u j)
  exact he ▸ hi ⟨j,x,y⟩

theorem finite_tests (h : AllContractions (b := b) (hb := hb) hs N) (J : Type) [Fintype J]
    (r : J → Env C → Prop) (hr : ∀ j, r j ∈ tests hs N C) :
    ∃ g, ∀ j, r j g := by
  classical
  unfold tests at hr
  simp only [Set.mem_ofPred_eq] at hr
  choose S hs' using hr
  let T := Finset.univ.biUnion S
  have he (j : J) : S j ⊆ T :=
    fun i hi => Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hi⟩
  choose q hq using fun j => hs' j T (he j)
  obtain ⟨g,hg⟩ := realize_ports h T q
  exact ⟨g,fun j => hq j g (hg j)⟩

theorem sequence (h : AllContractions (b := b) (hb := hb) hs N) {P : (ℕ → Env C) → Prop}
    (hP : ByStages (tests hs N C) P) : ∃ g, P g :=
  hP.obtain_sequence (finite_tests h)

end LeanK6.Exhaust
