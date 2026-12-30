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
public import LeanK6.TensorNorms.SimpleObjects.MarkedTypedCover
public import LeanK6.TensorNorms.SimpleObjects.MarkedCategoryMarks
public import LeanK6.InvariantTensors.StructureConstants.MarkedGeometricDimensions
/-!
Extend the original point and the point of its orbit closure to the common field of
the two geometric generic fibres. The inverse identities persist under this extension,
and averaging applies to the extended presentation.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Structure.Shape
open LeanK6.Rigidity LeanK6.IntegralTensors.Orbit LeanK6.Closure
variable {S k : Type} [Fintype S] [DecidableEq S] [Field k] (D : Shape S) (F : Rules S)

abbrev NativeFixedCover (y : D.Entry F → k) : Prop :=
  ∃ (I : Type) (_ : Finite I) (rep : I → D.FixedMarked F y)
    (q : I × {z : S → kˣ // D.Preserves z} → D.FixedMarked F y),
    (∀ p, (q p).val = F.scale p.2.val (rep p.1).val) ∧ Function.Surjective q ∧
    ∀ g, Finite {p // q p = g}

abbrev originalIntoGaugeOmega : k →+* GaugeOmega F k := (genericGaugeMap F).comp (Split.inc F.n k)
end LeanK6.Structure.Shape

namespace LeanK6.Simple.Data
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Exhaust LeanK6.Rigidity LeanK6.Structure LeanK6.Structure.Shape LeanK6.Fusion
open LeanK6.IntegralTensors.Orbit LeanK6.Closure Split
variable {K H ι S : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} {hb : Fits b t}
    {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
    [Fintype S] [DecidableEq S] (T : Data b hb hs S) [CharZero K]

theorem marked_cover_after_field_map {E : Type} [Field E] [IsAlgClosed E]
    (κ : K →+* E) (y : T.shape.Entry T.rules → K)
    (hy : OnClosure T.rules.n T.shape.src T.shape.tgt T.tuple y) :
    T.shape.NativeFixedCover T.rules (κ ∘ y) := by
  letI : CharZero E := charZero_of_injective_ringHom κ.injective
  let D := T.shape
  let F := T.rules
  let tr := extendTrivalent κ T.trivalent
  have hd := T.displays.extend κ
  have hy' := D.markedOnClosure_extend F κ T.tuple y hy
  have laws := T.closure_coherent y hy
  have hav : F.Averaging (D.assoc F (κ ∘ y)) :=
    hy'.averaging (D.assoc_regular F) fun g hg =>
      (tr.rebase g hg).averaging _ (D.fits_move F tr _ hd.assoc g hg)
  have native := laws.assoc_channels
  have ai : F.LeftInverse (D.assoc F (κ ∘ y)) := by
    intro a b c d
    have h := congrArg (fun M => M.map κ) (native.1 a b c d)
    rw [Matrix.map_mul,send_one] at h
    exact h
  have ai' (a b c d : S) : (D.assoc F (κ ∘ y)).m a b c d * (D.assoc F (κ ∘ y)).inv a b c d = 1 := by
    have h := congrArg (fun M => M.map κ) (native.2 a b c d)
    rw [Matrix.map_mul,send_one] at h
    exact h
  have bi (a b c : S) : D.uncrossing F (κ ∘ y) a b c * D.crossing F (κ ∘ y) a b c = 1 ∧
      D.crossing F (κ ∘ y) a b c * D.uncrossing F (κ ∘ y) a b c = 1 := by
    obtain ⟨l,r⟩ := laws.braid_channels a b c
    have lh := congrArg (fun M => M.map κ) l
    have rh := congrArg (fun M => M.map κ) r
    rw [Matrix.map_mul,send_one] at lh rh
    exact ⟨lh,rh⟩
  have ht (a : S) : ∃ z : Kˣ,
      (WordCategory.atom laws a).twist.hom = (z : K) • CategoryTheory.CategoryStruct.id _ := by
    obtain ⟨z,_,hz⟩ := T.closure_twist_scalar y hy a
    exact ⟨z,hz⟩
  exact D.marked_finite_cover_of_tensorators F _ (laws.marks_after_field_map ht κ) hav ai ai' bi

theorem native_omega_marked_covers (y : T.shape.Entry T.rules → K)
    (hy : OnClosure T.rules.n T.shape.src T.shape.tgt T.tuple y) :
    T.shape.NativeFixedCover T.rules (originalIntoGaugeOmega T.rules (k := K) ∘ T.tuple) ∧
    T.shape.NativeFixedCover T.rules (originalIntoGaugeOmega T.rules (k := K) ∘ y) := by
  exact ⟨T.marked_cover_after_field_map _ _ T.original_onClosure,T.marked_cover_after_field_map _ _ hy⟩
end LeanK6.Simple.Data
