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

public import LeanK6.LinkInvariants.RibbonTangles.Atomic
public import LeanK6.LinkInvariants.RibbonTangles.Transport

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Oriented presentations of finite words (§5.2) -/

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



open BraidClosure.Grid

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {P : J →ₐ[K] Matrix X X K} {Q : J →ₐ[K] Matrix Y Y K}

/-- A signed presentation keeps both orientations. The compatibility
condition is tested against every grid that crosses the simple atoms.
This allows an atom itself to be a direct sum of simples. -/
structure Charting (ρ : J ≃ₐ[K] SplitAlg K d) (T : Crossing K J)
    (hs : Function.Involutive (HopfAlgebra.antipode K (A := J)))
    (P : J →ₐ[K] Matrix X X K) where
  front : Grid ρ T hs X
  back : Grid ρ T hs X
  duality : front.Duality back
  acts : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (B : Grid ρ T hs Y)
    (Q : J →ₐ[K] Matrix Y Y K),
    (∀ i, B.Interchange (plus T ρ hs (.atom i)) Q (Code.simple ρ i)) →
    front.Interchange B P Q

namespace Charting
variable [CharZero K] [∀ i, NeZero (d i)]

theorem cross (a : Charting ρ T hs P) (b : Charting ρ T hs Q) :
    a.front.Interchange b.front P Q := by
  apply a.acts
  intro i
  apply b.acts
  intro j
  exact Interchange.plain T ρ hs (.atom i) (.atom j)

def cast {Q : J →ₐ[K] Matrix X X K} (a : Charting ρ T hs P) (e : P = Q) :
    Charting ρ T hs Q where
  front := a.front
  back := a.back
  duality := a.duality
  acts B R h := by rw [← e]; exact a.acts B R h

def atom (i : Fin n) : Charting ρ T hs (Code.simple ρ i) where
  front := plus T ρ hs (.atom i)
  back := minus T ρ hs (.atom i)
  duality := bare T ρ hs (.atom i)
  acts _ _ h := (h i).swap

def unit : Charting ρ T hs (Rep.unit K J) where
  front := empty T ρ hs
  back := empty T ρ hs
  duality := Duality.unit
  acts B R _ := Interchange.unit B R

def dual (a : Charting ρ T hs P) : Charting ρ T hs (Rep.dual P) where
  front := a.back
  back := a.front
  duality := a.duality.swap
  acts B R h := (a.acts B R h).dual a.duality

def tensor (a : Charting ρ T hs P) (b : Charting ρ T hs Q) :
    Charting ρ T hs (Rep.pair P Q) where
  front := a.front.tensor b.front
  back := (b.back.tensor a.back).pull (Equiv.prodComm X Y)
  duality := a.duality.tensor b.duality
  acts B R h := (a.acts B R h).tensor (b.acts B R h)

def sum {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {A : ∀ i, J →ₐ[K] Matrix (V i) (V i) K}
    (a : ∀ i, Charting ρ T hs (A i)) : Charting ρ T hs (Rep.direct A) where
  front := Grid.direct (fun i => (a i).front)
  back := Grid.direct (fun i => (a i).back)
  duality := Duality.direct (fun i => (a i).duality)
  acts B R h := Interchange.direct (fun i => (a i).acts B R h)

def transfer (a : Charting ρ T hs P) {E : Matrix Y X K} {F : Matrix X Y K}
    (h : E * F = 1) (h' : F * E = 1) (he : Rep.Hom P Q E) : Charting ρ T hs Q where
  front := changeGrid a.front E F h h'
  back := changeGrid a.back Fᵀ Eᵀ (by rw [← Matrix.transpose_mul,h,Matrix.transpose_one])
    (by rw [← Matrix.transpose_mul,h',Matrix.transpose_one])
  duality := change_dual a.duality h h'
  acts B R w := change_cross (a.acts B R w) h h' he

theorem arbitrary (P : J →ₐ[K] Matrix X X K) : Nonempty (Charting ρ T hs P) := by
  obtain ⟨I,hI,hI',f,E,F,h,h',hE⟩ := Atomic.factor ρ P
  let _ := hI
  let _ := hI'
  let a : ∀ i, Charting ρ T hs (Code.simple ρ (f i)) := fun i => atom (f i)
  exact ⟨(sum a).transfer h h' hE⟩

end Charting
end LeanK6.Ribbon
