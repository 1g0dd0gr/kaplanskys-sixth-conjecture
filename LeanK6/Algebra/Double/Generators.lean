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

public import LeanK6.TensorNorms.Filtrations.Read

@[expose] public section

/-! # A single matrix algebra for the two legs of the half-braiding -/
noncomputable section
namespace LeanK6.Power.Half
open Matrix LeanK6.GroundField Module
open scoped Kronecker

variable {K : Type*} [Field K] {ι J : Type*} [Fintype ι] [Fintype J]
  {t : Table ι} {x : Slot ι → K} {T : Table J}
  {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- Restriction of a representation of the common algebra along
the two fixed systems of generators. The last law is internal to
the algebra, before choosing any module on which it acts. -/
structure Generators (t : Table ι) (x : Slot ι → K) (T : Table J) where
  act : ι → J → K
  co : ι → J → K
  one : ∑ a, (t.unitCoeff a : K) • act a = fun j => (T.unitCoeff j : K)
  mul : ∀ a b, prodCoeff T (act a) (act b) = ∑ i, (t.mulCoeff a b i : K) • act i
  counital : ∑ a, counit x a • co a = fun j => (T.unitCoeff j : K)
  coassoc : ∀ a b, prodCoeff T (co b) (co a) = ∑ i, comul x i a b • co i
  mixed : ∀ h r, (∑ a, ∑ b, ∑ g, (comul x h a b * (t.mulCoeff g b r : K)) •
    prodCoeff T (co g) (act a)) =
    ∑ a, ∑ b, ∑ g, (comul x h a b * (t.mulCoeff a g r : K)) • prodCoeff T (act b) (co g)

namespace Generators
variable (G : Generators t x T) (R : Action T K V)

def action : Action t K V where
  mat a := R.eval (G.act a)
  unit := by simp only [← map_smul,← map_sum,G.one,R.eval_unit]
  mul a b := by simp only [R.eval_mul,G.mul,map_sum,map_smul]

def coaction : Coaction x V where
  mat a := R.eval (G.co a)
  counital := by simp only [← map_smul,← map_sum,G.counital,R.eval_unit]
  coassoc a b := by simp only [R.eval_mul,G.coassoc,map_sum,map_smul]

theorem compatible : CompatibleActionCoaction (G.action R) (G.coaction R) := by
  intro h r
  simp only [action,coaction,R.eval_mul,← map_smul,← map_sum,G.mixed]

end Generators

namespace Generators
variable [DecidableEq ι] [DecidableEq J] {z : Slot J → K}

/-- The compatibility conditions between the generator coefficients and the coproduct of
the double form a finite system independent of the words. -/
structure TensorLaws (G : Generators t x T) (z : Slot J → K) : Prop where
  actUnit : ∀ h, ∑ a, G.act h a * counit z a = counit x h
  coUnit : ∀ h, ∑ a, G.co h a * counit z a = (t.unitCoeff h : K)
  actDelta : ∀ h, ∑ k, G.act h k • comul z k =
    ∑ a, ∑ b, comul x h a b • (fun i j => G.act a i * G.act b j)
  coDelta : ∀ h, ∑ k, G.co h k • comul z k =
    ∑ a, ∑ b, (t.mulCoeff a b h : K) • (fun i j => G.co a i * G.co b j)

variable {G : Generators t x T}

theorem tensor_compatible (hx : Valid t x) (hz : Valid T z) (L : G.TensorLaws z)
    (A : Action T K V) (B : Action T K W) (h : ι) :
    (G.action (A.tensor hz B)).mat h =
      ((G.action A).tensor hx (G.action B)).mat h ∧
    (G.coaction (A.tensor hz B)).mat h =
      ((G.coaction A).tensor hx (G.coaction B)).mat h := by
  constructor
  · change ∑ k, G.act h k • combine A.mat B.mat (comul z k) =
      combine (G.action A).mat (G.action B).mat (comul x h)
    simp only [← map_smul,← map_sum]
    rw [L.actDelta]
    simp only [map_sum,map_smul,combine_pure]
    rfl
  · change ∑ k, G.co h k • combine A.mat B.mat (comul z k) =
      combine (G.coaction A).mat (G.coaction B).mat (fun a b => (t.mulCoeff a b h : K))
    simp only [← map_smul,← map_sum]
    rw [L.coDelta]
    simp only [map_sum,map_smul,combine_pure]
    rfl

theorem unit_compatible (hx : Valid t x) (hz : Valid T z) (L : G.TensorLaws z) (h : ι) :
    (G.action (ActWord.empty hz).data).mat h = (ActWord.empty hx).data.mat h ∧
    (G.coaction (ActWord.empty hz).data).mat h = (CoWord.empty hx).data.mat h := by
  constructor
  · change ∑ j, G.act h j • counit z j • (1 : Matrix PUnit PUnit K) = counit x h • 1
    simp only [smul_smul, ← Finset.sum_smul, L.actUnit]
  · change ∑ j, G.co h j • counit z j • (1 : Matrix PUnit PUnit K) = (t.unitCoeff h : K) • 1
    simp only [smul_smul, ← Finset.sum_smul, L.coUnit]

end Generators

end LeanK6.Power.Half

namespace LeanK6.Power.Half.Double.Block
open Module LeanK6.GroundField
universe v
variable {K ι J : Type*} [Field K] [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J]
  {t : Table ι} {x : Slot ι → K} {T : Table J}

/-- The action, coaction, counit, coproduct, and dual use a single split matrix basis for
both objects and morphisms. -/
structure Realizes (G : Generators t x T) (z : Slot J → K) : Prop where
  valid : Valid T z
  tensor : G.TensorLaws z
  actS : ∀ h, (∑ j, G.act h j • antipode z j) = ∑ a, antipode x h a • G.act a
  coS : ∀ h, (∑ j, G.co h j • antipode z j) = ∑ a, antipode x a h • G.co a
  detects : ∀ i, G.act i ≠ 0
  objects : ∀ {V : Type v} [Fintype V] [DecidableEq V] (R : Action t K V) (A : Coaction x V),
    CompatibleActionCoaction R A → ∃ Q : Action T K V, (G.action Q).mat = R.mat ∧ (G.coaction Q).mat = A.mat
  maps : ∀ {V W : Type v} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (R : Action T K V) (S : Action T K W) (f : Matrix W V K),
    (∀ j, f * R.mat j = S.mat j * f) ↔
      (∀ i, f * (G.action R).mat i = (G.action S).mat i * f) ∧
      (∀ i, f * (G.coaction R).mat i = (G.coaction S).mat i * f)

end LeanK6.Power.Half.Double.Block
