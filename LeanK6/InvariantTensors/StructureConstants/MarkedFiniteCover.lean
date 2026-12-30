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

public import LeanK6.InvariantTensors.StructureConstants.Move
public import LeanK6.InvariantTensors.StructureConstants.Preserve
public import LeanK6.InvariantTensors.StructureConstants.Classes
public import LeanK6.InvariantTensors.FusionRules.Average

/-!
Finiteness of the scalar fibres on field-valued points of the marked stabilizer at a
point of the orbit closure (§5.4).
-/
@[expose] public section
noncomputable section
namespace LeanK6.Structure.Shape
open LeanK6.Rigidity LeanK6.IntegralTensors.Orbit LeanK6.Fusion LeanK6.Closure

variable {S k : Type} [Fintype S] [DecidableEq S] [Field k]
    (D : Shape S) (F : Rules S)

abbrev FixedMarked (y : D.Entry F → k) :=
  {g : GaugeIndex F.n → k // IsGauge F.n g ∧ transformed F.n D.src D.tgt y g = y}

theorem remove_rep (g h : GaugeIndex F.n → k) (hg : IsGauge F.n g) :
    compose F.n (flip F.n g) (compose F.n g h) = h := by
  funext ⟨l,b,i,j⟩
  have hinv : matrixAt F.n g l false * matrixAt F.n g l true = 1 := hg l false
  cases b
  · have e : (matrixAt F.n h l false * matrixAt F.n g l false) * matrixAt F.n g l true =
        matrixAt F.n h l false := by rw [Matrix.mul_assoc,hinv,Matrix.mul_one]
    exact congrFun (congrFun e i) j
  · have e : matrixAt F.n g l false * (matrixAt F.n g l true * matrixAt F.n h l true) =
        matrixAt F.n h l true := by rw [← Matrix.mul_assoc,hinv,Matrix.one_mul]
    exact congrFun (congrFun e i) j

/-- Finite representatives of the marked stabilizer, translated by the common simple
scalars fixing the unit and dual pairs. Each fibre of the displayed surjection is
finite by the repeated-constituent bound. -/
theorem marked_finite_cover [CharZero k] [IsAlgClosed k]
    {V : S → Type} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    (T : Trivalent F V k) (x : D.Entry F → k)
    (ht : T.Fits (D.assoc F x)) (hc : ∀ m, D.bubble F x m ≠ 0)
    (y : D.Entry F → k) (hy : OnClosure F.n D.src D.tgt x y) :
    ∃ (I : Type) (_ : Finite I) (rep : I → D.FixedMarked F y)
      (q : I × {z : S → kˣ // D.Preserves z} → D.FixedMarked F y),
      (∀ p, (q p).val = F.scale p.2.val (rep p.1).val) ∧ Function.Surjective q ∧
      ∀ g, Finite {p // q p = g} := by
  classical
  have hi : F.LeftInverse (D.assoc F y) :=
    hy.leftInverse (D.assoc_regular F) fun g hg =>
      (T.rebase g hg).leftInverse _ (D.fits_move F T x ht g hg)
  have ha : F.Averaging (D.assoc F y) :=
    hy.averaging (D.assoc_regular F) fun g hg =>
      (T.rebase g hg).averaging _ (D.fits_move F T x ht g hg)
  obtain ⟨I,hI,r,hr,h⟩ := F.tensor_classes (D.assoc F y) hi ha
  let U := {i : I // ∃ w, transformed F.n D.src D.tgt y (F.scale w (r i)) = y}
  let w (i : U) := Classical.choose i.property
  let rep (i : U) : D.FixedMarked F y :=
    ⟨F.scale (w i) (r i.val), compose_ok _ (hr _).1 (F.scalar_ok _), Classical.choose_spec i.property⟩
  let P := {z : S → kˣ // D.Preserves z}
  let q (p : U × P) : D.FixedMarked F y :=
    ⟨F.scale p.2.val (rep p.1).val, compose_ok _ (rep p.1).property.1 (F.scalar_ok _), by
      rw [Rules.scale,← transformed_compose,(D.scalar_iff F x y hy hc p.2.val).mpr p.2.property]
      exact (rep p.1).property.2⟩
  refine ⟨U,inferInstance,rep,q,fun _ => rfl,?_,?_⟩
  · intro g
    obtain ⟨i,z,he⟩ := h g.val (D.tensor_fixed F y g.val g.property.1 g.property.2)
    let j : U := ⟨i,z,he ▸ g.property.2⟩
    let u := z / w j
    have he' : g.val = F.scale u (rep j).val := he.trans (F.scale_quot z (w j) (r i)).symm
    have hu : transformed F.n D.src D.tgt y (F.scalar u) = y := by
      have hh := congrArg (fun v => transformed F.n D.src D.tgt v (flip F.n (rep j).val))
        (g.property.2.trans (rep j).property.2.symm)
      rw [he',Rules.scale,← transformed_compose] at hh
      exact (cancel _ _ _ _ (rep j).property.1).symm.trans
        (hh.trans (cancel _ _ _ _ (rep j).property.1))
    exact ⟨⟨j,⟨u,(D.scalar_iff F x y hy hc u).mp hu⟩⟩,Subtype.ext he'.symm⟩
  · intro g
    let E (i : U) := {z : S → kˣ // F.scalar z = compose F.n (flip F.n (rep i).val) g.val}
    letI (i : U) : Finite (E i) := F.finite_scalar_fibre _
    let f (a : {p // q p = g}) : Sigma E :=
      ⟨a.val.1,a.val.2.val,by
        have hh : F.scale a.val.2.val (rep a.val.1).val = g.val :=
          congrArg Subtype.val a.property
        rw [← hh,Rules.scale,remove_rep F _ _ (rep a.val.1).property.1]⟩
    apply Finite.of_injective f
    intro a b hab
    have zz := congrArg (fun p : Sigma E => (p.1,p.2.val)) hab
    have h₁ : a.val.1 = b.val.1 := congrArg (fun p : U × (S → kˣ) => p.1) zz
    have h₂ : a.val.2.val = b.val.2.val := congrArg (fun p : U × (S → kˣ) => p.2) zz
    exact Subtype.ext (Prod.ext h₁ (Subtype.ext h₂))

end LeanK6.Structure.Shape
