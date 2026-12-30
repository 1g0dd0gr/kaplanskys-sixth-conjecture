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

public import LeanK6.Rigidity.HarmonicForms.Product

@[expose] public section

set_option autoImplicit false

/-! §4.1. The theory of canonical harmonic one-forms exists. The
structures are the Kähler structures on the universal cover with a proper
cocompact action of the fundamental group by holomorphic isometries, and
the integral of the canonical representative of a class is the difference
of the values of a canonical primitive. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic
open Cochain Canonical Elliptic

/-- A Kähler structure on a nonempty universal cover. -/
structure Model (A : Cover) : Type 1 where
  K : ClosedHermitianForm A.group A.space
  ne : Nonempty A.space

namespace Model
variable {A B : Cover} (s : Model A) {E : Type} [AddCommGroup E] [Module ℂ E]

/-- A canonical primitive of a cocycle. -/
structure Prim (ρ : A.group →* Module.End ℂ E) (z : Z ρ) (F : A.space → E) : Prop where
  canon : s.K.Canon ρ F
  move : ∀ g p, F (g • p) = ρ g (F p)+z.val g

variable {s} {ρ : A.group →* Module.End ℂ E}

theorem Prim.add {z w : Z ρ} {F G : A.space → E} (hF : s.Prim ρ z F) (hG : s.Prim ρ w G) :
    s.Prim ρ (z+w) fun p => F p+G p := ⟨hF.canon.add hG.canon,fun g p => by
  change _ = ρ g (F p+G p)+(z.val g+w.val g)
  rw [hF.move,hG.move,map_add]; abel⟩

theorem Prim.smul {z : Z ρ} {F : A.space → E} (hF : s.Prim ρ z F) (r : ℂ) :
    s.Prim ρ (r • z) fun p => r • F p := ⟨hF.canon.smul r,fun g p => by
  change _ = ρ g (r • F p)+r • z.val g
  rw [hF.move,map_smul,smul_add]⟩

variable (s ρ) in
theorem Prim.const (v : E) : s.Prim ρ (diff ρ v) fun _ => v :=
  ⟨ClosedHermitianForm.Canon.const s.K ρ v,fun g _ => (add_sub_cancel (ρ g v) v).symm⟩

section Finite
variable [FiniteDimensional ℂ E]

theorem Prim.unique (hρ : Semisimple ρ) {z : Z ρ} {F G : A.space → E} (hF : s.Prim ρ z F)
    (hG : s.Prim ρ z G) (x y : A.space) : F x-F y = G x-G y := by
  have := s.ne
  exact hF.canon.unique hρ hG.canon hF.move hG.move x y

variable (s) in
theorem exists_prim (hρ : Semisimple ρ) (z : Z ρ) : ∃ F, s.Prim ρ z F := by
  have := s.ne
  obtain ⟨F,cF,mF⟩ := s.K.exists_canon E ρ hρ z.val fun g h => by rw [z.property g h,add_comm]
  exact ⟨F,cF,mF⟩

variable (s) in
/-- The integrals of the canonical representative of a cocycle. -/
def formZ (hρ : Semisimple ρ) : Z ρ →ₗ[ℂ] A.space → A.space → E where
  toFun z x y := (s.exists_prim hρ z).choose x-(s.exists_prim hρ z).choose y
  map_add' z w := funext fun x => funext fun y => by
    refine ((s.exists_prim hρ (z+w)).choose_spec.unique hρ
      ((s.exists_prim hρ z).choose_spec.add (s.exists_prim hρ w).choose_spec) x y).trans ?_
    exact add_sub_add_comm _ _ _ _
  map_smul' r z := funext fun x => funext fun y => by
    refine ((s.exists_prim hρ (r • z)).choose_spec.unique hρ
      ((s.exists_prim hρ z).choose_spec.smul r) x y).trans ?_
    exact (smul_sub _ _ _).symm

theorem formZ_eq (hρ : Semisimple ρ) {z : Z ρ} {F : A.space → E} (hF : s.Prim ρ z F)
    (x y : A.space) : s.formZ hρ z x y = F x-F y :=
  (s.exists_prim hρ z).choose_spec.unique hρ hF x y
end Finite

variable (s ρ) in
open Classical in
/-- The integrals of the canonical representative of a class. -/
def form : H1 ρ →ₗ[ℂ] A.space → A.space → E :=
  if h : FiniteDimensional ℂ E ∧ Semisimple ρ then
    haveI := h.1
    Submodule.liftQ _ (s.formZ h.2) (by
      rintro _ ⟨v,rfl⟩
      refine LinearMap.mem_ker.mpr (funext fun x => funext fun y => ?_)
      rw [formZ_eq h.2 (Prim.const s ρ v)]
      exact sub_self v)
  else 0

theorem form_eq [i : FiniteDimensional ℂ E] (hρ : Semisimple ρ) {z : Z ρ} {F : A.space → E}
    (hF : s.Prim ρ z F) (x y : A.space) :
    s.form ρ (Submodule.Quotient.mk z) x y = F x-F y := by
  rw [form,dite_eq_left ⟨i,hρ⟩]
  exact formZ_eq hρ hF x y

/-- The product of two Kähler structures. -/
def prod (s : Model A) (t : Model B) : Model (A.prod B) where
  K := letI : MulAction (A.group × B.group) (A.space × B.space) := (A.prod B).act
    ClosedHermitianForm.prod s.K t.K fun _ _ => rfl
  ne := by
    obtain ⟨x⟩ := s.ne
    obtain ⟨y⟩ := t.ne
    exact ⟨(x,y)⟩

theorem hol_left (s : Model A) (t : Model B) (y : B.space) :
    ClosedHermitianForm.Hol s.K (s.prod t).K (A.left B y).map :=
  letI : MulAction (A.group × B.group) (A.space × B.space) := (A.prod B).act
  ClosedHermitianForm.hol_left s.K t.K (fun _ _ => rfl) y

theorem hol_right (s : Model A) (t : Model B) (x : A.space) :
    ClosedHermitianForm.Hol t.K (s.prod t).K (A.right B x).map :=
  letI : MulAction (A.group × B.group) (A.space × B.space) := (A.prod B).act
  ClosedHermitianForm.hol_right s.K t.K (fun _ _ => rfl) x
end Model

/-- The canonical harmonic one-forms on Kähler manifolds with a proper
cocompact action, with their compatibility with sums, isomorphisms and
holomorphic pullbacks. -/
def theory : Theory where
  Str := Model
  Alg s t f := ClosedHermitianForm.Hol s.K t.K f.map
  comp hf hg := hf.comp hg
  prod := Model.prod
  alg_left := Model.hol_left
  alg_right := Model.hol_right
  form s _ _ _ ρ := s.form ρ
  deck s _ _ _ _ ρ hρ z := by
    obtain ⟨F,hF⟩ := s.exists_prim hρ z
    exact ⟨F,fun x y => (Model.form_eq hρ hF x y).symm,hF.move⟩
  sum s _ _ _ _ _ _ _ _ ρ σ hρ hσ a b x y := by
    obtain ⟨F,hF⟩ := s.exists_prim hρ a
    obtain ⟨G,hG⟩ := s.exists_prim hσ b
    have h : s.Prim (sumRep ρ σ) (pairZ a b) fun p => (F p,G p) :=
      ⟨hF.canon.pair hG.canon,fun g p => Prod.ext (hF.move g p) (hG.move g p)⟩
    rw [Model.form_eq (hρ.sum hσ) h,Model.form_eq hρ hF,Model.form_eq hσ hG]; rfl
  iso s _ _ _ _ _ _ _ _ ρ σ e he hρ c x y := by
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨F,hF⟩ := s.exists_prim hρ z
    have h : s.Prim σ (mapZ ρ σ e.toLinearMap he z) fun p => e (F p) :=
      ⟨hF.canon.map e.toLinearMap he,fun g p => by
        change e (F (g • p)) = σ g (e (F p))+e (z.val g)
        rw [hF.move,map_add]
        exact congrArg (·+e (z.val g)) (he g (F p))⟩
    rw [Model.form_eq hρ hF,map_sub]
    exact Model.form_eq (hρ.transport e he) h x y
  semisimple {A B s t f} hf E _ _ _ ρ hρ := by
    have := s.ne
    have := t.ne
    exact ClosedHermitianForm.pull_semisimple hf f.equiv E ρ hρ
  pull {A B s t f} hf E _ _ _ ρ hρ c x y := by
    have := s.ne
    have := t.ne
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨F,hF⟩ := t.exists_prim hρ z
    have h : s.Prim (ρ.comp f.hom) (resZ ρ f.hom z) fun p => F (f.map p) :=
      ⟨ClosedHermitianForm.pull_canon hf f.equiv E ρ hρ F hF.canon,fun g p => by
        rw [f.equiv,hF.move]; rfl⟩
    rw [Model.form_eq hρ hF]
    exact Model.form_eq (ClosedHermitianForm.pull_semisimple hf f.equiv E ρ hρ) h x y

end LeanK6.PeriodMaps.Harmonic
end
