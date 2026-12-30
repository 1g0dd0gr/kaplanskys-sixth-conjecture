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

public import LeanK6.Moduli.RootStacks.Equations.Switch

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
variable {m r : ℕ} {T : Tree m}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

variable {t : Test T} {U V : Tree m}

namespace Formula

theorem endpoints (A : Distance m) (q : Curves m) :
    A.a ∈ A.locus q ∧ A.b ∈ A.locus q := by
  obtain ⟨x,rfl⟩ := forget_surjective 1 q
  exact ⟨(A.fork x).left,(A.fork x).right⟩

def ratio (A B : Distance m)
    (g : ∀ q : Coarse T ℂ, t.Open q → A.Inside B q.curve) : Formula t :=
  read B.a A.b B.b (fun q h => g q h (endpoints A _).2) -
    read B.a A.a B.b (fun q h => g q h (endpoints A _).1)

theorem ratio_complex (A B : Distance m)
    (g : ∀ q : Coarse T ℂ, t.Open q → A.Inside B q.curve)
    (q : Coarse T ℂ) (h : t.Open q) :
    (ratio A B g).val q h = A.quotientValue B q.curve := by
  exact congrArg₂ (· - ·)
    (read_complex B.a A.b B.b (fun x o => g x o (endpoints A _).2) q h)
    (read_complex B.a A.a B.b (fun x o => g x o (endpoints A _).1) q h)

end Formula

namespace Plot

def divisor (p : Plot t U) (k : Index m) : Formula t where
  val q h := (p.val q h).sectionAt k
  map f q h := by rw [← Coarse.section_push,p.map]

theorem divisor_complex (p : Plot t U) (k : Index m) (q : Coarse T ℂ) (h : t.Open q) :
    (p.divisor k).val q h = sectionAt U q.curve k := by
  change (p.val q h).sectionAt k = _
  rw [← Coarse.curve_section,p.complex]

end Plot

namespace Lines

variable (hm : 2 ≤ m) (a : InChart t U) (b : InChart t V)

include a b in
theorem marking (i : Option (Fin m)) :
    ∃ f : Formula t, ∀ (q : Coarse T ℂ) (h : t.Open q),
      f.val q h = changeAt hm U V q.curve (.inl i) := by
  have e (q : Coarse T ℂ) (h : t.Open q) :=
    (Distance.marking_at hm (a q h) i).same (Distance.marking_at hm (b q h) i)
  cases i
  · exact ⟨Formula.ratio _ _ (fun q h => (e q h).symm.le),
      fun q h => Formula.ratio_complex _ _ _ q h⟩
  · exact ⟨Formula.ratio _ _ (fun q h => (e q h).le),
      fun q h => Formula.ratio_complex _ _ _ q h⟩

include a b in
theorem cut (D : Cut m) :
    ∃ f : Formula t, ∀ (q : Coarse T ℂ) (h : t.Open q),
      f.val q h = changeAt hm U V q.curve (.inr D) := by
  let k : Index m := .inr D
  have e (q : Coarse T ℂ) (h : t.Open q) := change_section hm (a q h) (b q h) k
  by_cases u : D.val ∈ U.vertices
  · by_cases v : D.val ∈ V.vertices
    · let A := axis (D.strand u)
      let B := axis (D.strand v)
      have l (q : Coarse T ℂ) (h : t.Open q) : B.low.Inside A.low q.curve :=
        (B.low_agree A rfl (b q h) (a q h)).le
      have d (q : Coarse T ℂ) (h : t.Open q) : A.high.Inside B.high q.curve :=
        A.high_le B rfl (a q h) (b q h)
      refine ⟨Formula.ratio _ _ l * Formula.ratio _ _ d,fun q h => ?_⟩
      simp only [changeAt,Sum.elim_inr,Cut.transition,dite_eq_left u,dite_eq_left v]
      exact congrArg₂ (· * ·) (Formula.ratio_complex _ _ l q h) (Formula.ratio_complex _ _ d q h)
    have t1 (q : Coarse T ℂ) (h : t.Open q) :
        changeAt hm U V q.curve k * ((Plot.target a).divisor k).val q h = 1 := by
      rw [Plot.divisor_complex,e q h]
      exact dite_eq_right v
    let un := fun q h => IsUnit.of_mul_eq_one_right _ (t1 q h)
    refine ⟨((Plot.target a).divisor k).inv un,fun q h => ?_⟩
    rw [Formula.inv_complex]
    exact inv_eq_of_mul_eq_one_left (t1 q h)
  · refine ⟨(Plot.target b).divisor k,fun q h => ?_⟩
    rw [Plot.divisor_complex,← e q h,show sectionAt U q.curve k = 1 from dite_eq_right u,mul_one]

include a b in
theorem regular (k : Index m) :
    ∃ f : Formula t, ∀ (q : Coarse T ℂ) (h : t.Open q),
      f.val q h = changeAt hm U V q.curve k := by
  rcases k with i|D
  · exact marking hm a b i
  · exact cut hm a b D

def transition (k : Index m) : Formula t := (regular hm a b k).choose

theorem complex (k : Index m) (q : Coarse T ℂ) (h : t.Open q) :
    (transition hm a b k).val q h = changeAt hm U V q.curve k :=
  (regular hm a b k).choose_spec q h

theorem unit (k : Index m) (q : Coarse T R) (h : t.Open q) :
    IsUnit ((transition hm a b k).val q h) :=
  (transition hm a b k).unit (fun x o => by
    rw [complex,isUnit_iff_ne_zero]; exact change_ne hm (a x o) (b x o) k) q h

end Lines

end LeanK6.Divisibility.RootAlgebra
end
