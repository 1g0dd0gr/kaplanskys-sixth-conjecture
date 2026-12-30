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
public import LeanK6.TensorNorms.SimpleObjects.MarkedIdentityStructures
public import LeanK6.InvariantTensors.StructureConstants.MarkedFiniteCover
/-!
Tensor structures on the identity functor have finitely many tensor isomorphism
classes. Choose representatives of the classes occurring in the marked stabilizer.
Preservation of the braiding, the unit and the duality arrows restricts the
scalars and gives a cover of the stabilizer.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Structure.Shape
open LeanK6.Rigidity LeanK6.IntegralTensors.Orbit LeanK6.Closure LeanK6.Fusion
variable {S k : Type} [Fintype S] [DecidableEq S] [Field k] (D : Shape S) (F : Rules S)
abbrev ActualTensorator (y : D.Entry F → k) := {g : GaugeIndex F.n → k // D.MarkedTensorator F y g}

open LeanK6.Rigidity.Rules in
omit [DecidableEq S] in
theorem preserves_of_marks (y : D.Entry F → k) (hc : ∀ m, D.up F y m ≠ 0) (z : S → kˣ)
    (hz : transformed F.n D.src D.tgt y (F.scalar z) = y) : D.Preserves z := by
  have he (m : Mark S) : ratio z (D.label m) = 1 := by
    simpa only [src,tgt,factor_cons,factor_nil,mul_one] using
      F.factor_eq D.src D.tgt y z hz (.marked m false) (hc m)
  have hu : z D.unit = 1 := by
    simpa [label,ratio] using he (.left D.unit)
  exact ⟨hu,fun a => by simpa [label,ratio,hu] using he (.cup a)⟩

theorem markedTensorator_representatives [CharZero k] [IsAlgClosed k]
    (y : D.Entry F → k) (hc : ∀ m, D.up F y m ≠ 0)
    (ha : F.Averaging (D.assoc F y))
    (hi : F.LeftInverse (D.assoc F y))
    (hi' : ∀ a b c e, (D.assoc F y).m a b c e * (D.assoc F y).inv a b c e = 1)
    (hb : ∀ a b c, D.uncrossing F y a b c * D.crossing F y a b c = 1 ∧
                    D.crossing F y a b c * D.uncrossing F y a b c = 1) :
    ∃ (I : Type) (_ : Finite I) (rep : I → D.ActualTensorator F y),
       ∀ g : D.ActualTensorator F y, ∃ (i : I) (z : {z : S → kˣ // D.Preserves z}),
         g.val = F.scale z.val (rep i).val := by
  classical
  obtain ⟨J,hJ,r,hr,classes⟩ := F.tensor_classes (D.assoc F y) hi ha
  let I := {j : J // ∃ w, D.MarkedTensorator F y (F.scale w (r j))}
  let w (i : I) := Classical.choose i.property
  let rep (i : I) : D.ActualTensorator F y := ⟨F.scale (w i) (r i.val),Classical.choose_spec i.property⟩
  refine ⟨I,inferInstance,rep,?_⟩
  intro g
  obtain ⟨j,z,he⟩ := classes g.val g.property.tensor
  let i : I := ⟨j,z, he ▸ g.property⟩
  let u := z / w i
  have hrep : g.val = F.scale u (rep i).val := he.trans (F.scale_quot z (w i) (r j)).symm
  have fixedG := D.fixed_of_tensorator F y g.val g.property hi hi' hb
  have fixedR := D.fixed_of_tensorator F y (rep i).val (rep i).property hi hi' hb
  have raw := congrArg (fun v => transformed F.n D.src D.tgt v (flip F.n (rep i).val)) (fixedG.trans fixedR.symm)
  rw [hrep,Rules.scale,← transformed_compose] at raw
  have hfix : transformed F.n D.src D.tgt y (F.scalar u) = y :=
    (cancel _ _ _ _ (rep i).property.tensor.1).symm.trans
      (raw.trans (cancel _ _ _ _ (rep i).property.tensor.1))
  exact ⟨i,⟨u,D.preserves_of_marks F y hc u hfix⟩,hrep⟩

/-- The dimension estimate uses the given field, representatives,
gauge, and marked arrows. -/
theorem marked_finite_cover_of_tensorators [CharZero k] [IsAlgClosed k]
    (y : D.Entry F → k) (hc : ∀ m, D.up F y m ≠ 0)
    (ha : F.Averaging (D.assoc F y)) (hi : F.LeftInverse (D.assoc F y))
    (hi' : ∀ a b c e, (D.assoc F y).m a b c e * (D.assoc F y).inv a b c e = 1)
    (hb : ∀ a b c, D.uncrossing F y a b c * D.crossing F y a b c = 1 ∧
                    D.crossing F y a b c * D.uncrossing F y a b c = 1) :
    ∃ (I : Type) (_ : Finite I) (rep : I → D.FixedMarked F y)
      (q : I × {z : S → kˣ // D.Preserves z} → D.FixedMarked F y),
      (∀ p, (q p).val = F.scale p.2.val (rep p.1).val) ∧ Function.Surjective q ∧
      ∀ g, Finite {p // q p = g} := by
  classical
  obtain ⟨I,hI,r,hr⟩ := D.markedTensorator_representatives F y hc ha hi hi' hb
  let rep (i : I) : D.FixedMarked F y := ⟨(r i).val,(r i).property.tensor.1,
    D.fixed_of_tensorator F y (r i).val (r i).property hi hi' hb⟩
  let q (p : I × {z : S → kˣ // D.Preserves z}) : D.FixedMarked F y :=
    ⟨F.scale p.2.val (rep p.1).val,compose_ok _ (rep p.1).property.1 (F.scalar_ok _),by
      rw [Rules.scale,← transformed_compose,F.scalar_fixed _ _ _ _ (D.balanced p.2.val p.2.property)]
      exact (rep p.1).property.2⟩
  refine ⟨I,hI,rep,q,fun _ => rfl,?_,?_⟩
  · intro g
    obtain ⟨i,z,h⟩ := hr ⟨g.val,D.tensorator_of_fixed F y g.val g.property.1 g.property.2⟩
    exact ⟨(i,z),Subtype.ext h.symm⟩
  · intro g
    let E (i : I) := {z : S → kˣ // F.scalar z = compose F.n (flip F.n (rep i).val) g.val}
    letI (i : I) : Finite (E i) := F.finite_scalar_fibre _
    let f (a : {p // q p = g}) : Sigma E :=
      ⟨a.val.1,a.val.2.val,by
        have hh : F.scale a.val.2.val (rep a.val.1).val = g.val := congrArg Subtype.val a.property
        rw [← hh,Rules.scale,remove_rep F _ _ (rep a.val.1).property.1]⟩
    apply Finite.of_injective f
    intro a b hab
    have zz := congrArg (fun p : Sigma E => (p.1,p.2.val)) hab
    have h₁ : a.val.1 = b.val.1 := congrArg (fun p : I × (S → kˣ) => p.1) zz
    have h₂ : a.val.2.val = b.val.2.val := congrArg (fun p : I × (S → kˣ) => p.2) zz
    exact Subtype.ext (Prod.ext h₁ (Subtype.ext h₂))
end LeanK6.Structure.Shape
