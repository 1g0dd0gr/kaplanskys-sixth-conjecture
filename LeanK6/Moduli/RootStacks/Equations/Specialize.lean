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

public import LeanK6.Moduli.RootStacks.Equations.Detection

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
variable {R S : Type} [CommRing R] [CommRing S]


namespace Detected

theorem factor [Algebra ℂ R] (h : Detected R) (t : R) (g : R →+* S) (hu : IsUnit (g t)) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B), Detected B ∧
      ∃ (i : R →+* B) (f : B →+* S), IsUnit (i t) ∧ f.comp i = g :=
  ⟨Localization.Away t,inferInstance,inferInstance,h.shrink t,algebraMap R _,IsLocalization.Away.lift t hu,
   IsLocalization.Away.algebraMap_isUnit t,IsLocalization.Away.lift_comp t hu⟩

theorem tuple [Algebra ℂ R] {I : Type} [Fintype I] (y : I → R) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A), Detected A ∧
      ∃ (x : I → A) (f : A →+* R), f ∘ x = y :=
  ⟨MvPolynomial I ℂ,inferInstance,inferInstance,polynomial I,X,(aeval y).toRingHom,
    funext fun i => aeval_X _ i⟩

end Detected

namespace Coarse

theorem push_comp {A : Type} [CommRing A] (f : R →+* S) (g : S →+* A) (x : Coarse T R) :
    push g (push f x) = push (g.comp f) x := rfl

theorem generic [Algebra ℂ R] (q : Coarse T R) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra ℂ S), Detected S ∧ ∃ (x : Coarse T S) (f : S →+* R), push f x = q := by
  obtain ⟨A,_,_,d,z,g,e⟩ := Detected.tuple (Sum.elim q.shape q.normal)
  let s : T.Free → A := z ∘ Sum.inl
  let v : T.Node → A := z ∘ Sum.inr
  have gs : g ∘ s = q.shape := funext fun k => congrFun e (.inl k)
  have gv : g ∘ v = q.normal := funext fun k => congrFun e (.inr k)
  have h : IsUnit (g (denominator s v)) := by
    rw [denominator_map,gs,gv]; exact q.admissible
  obtain ⟨B,_,_,db,i,f,hi,fi⟩ := d.factor _ g h
  rw [denominator_map] at hi
  refine ⟨B,inferInstance,inferInstance,db,⟨i ∘ s,i ∘ v,hi⟩,f,ext ?_ ?_⟩
  · exact (congrArg (fun j : A →+* R => j ∘ s) fi).trans gs
  · exact (congrArg (fun j : A →+* R => j ∘ v) fi).trans gv

end Coarse

structure Test (T : Tree m) where
  val : ∀ {R : Type} [CommRing R], Coarse T R → R
  map : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (q : Coarse T R),
    f (val q) = val (q.push f)

namespace Test

abbrev Open (t : Test T) (q : Coarse T R) := IsUnit (t.val q)

theorem push (t : Test T) (f : R →+* S) {q : Coarse T R} (h : t.Open q) :
    t.Open (q.push f) := by
  change IsUnit _
  rw [← t.map]
  exact h.map f

instance : One (Test T) := ⟨⟨fun _ => 1,fun f _ => map_one f⟩⟩

instance : Mul (Test T) := ⟨fun a b => ⟨fun x => a.val x * b.val x, fun f q => by
  rw [map_mul,a.map,b.map]⟩⟩

theorem open_mul {a b : Test T} {q : Coarse T R} :
    (a*b).Open q ↔ a.Open q ∧ b.Open q := IsUnit.mul_iff


theorem specialize [Algebra ℂ R] {t : Test T} {q : Coarse T R} (h : t.Open q) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra ℂ S), Detected S ∧
      ∃ x : Coarse T S, t.Open x ∧ ∃ f : S →+* R, x.push f = q := by
  obtain ⟨A,_,_,d,x,g,rfl⟩ := q.generic
  have u : IsUnit (g (t.val x)) := by rw [t.map]; exact h
  obtain ⟨B,_,_,db,i,f,hi,e⟩ := d.factor _ g u
  rw [t.map] at hi
  exact ⟨B,inferInstance,inferInstance,db,x.push i,hi,f,by rw [Coarse.push_comp,e]⟩

end Test

end LeanK6.Divisibility.RootAlgebra
end
