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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.AffineFamily

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open scoped Classical

open Algebraic
open Moduli Moduli.Tree CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models
open Universal AlgebraicGeometry

namespace FamilyOf

variable {m : ℕ} {S T U : Site} {d : Data m S.unop} (hm : 2 ≤ m)
open Data.Moving

def InNode (B : Seam d) (f : T ⟶ S) (x y : T.unop) (u : At (π hm d) f) : Prop :=
  Universal.NodeAt (points hm d f u) (B.pull f.unop.hom.toRingHom) x y

def Parameter (B : Seam d) (z : S.unop) : Prop :=
  ∀ {T : Site} (f : T ⟶ S) (x y : T.unop), Around (B.pull f.unop.hom.toRingHom) x y →
    ((∃! u : At (π hm d) f, InNode hm B f x y u) ↔ x * y = f.unop.hom z)

theorem unique_via_equiv {X Y : Type*} (e : X ≃ Y) (p : Y → Prop) :
    (∃! x : X, p (e x)) ↔ ∃! y : Y, p y := by
  constructor
  · rintro ⟨x,h,l⟩
    refine ⟨e x,h,?_⟩
    intro y k
    obtain ⟨a,rfl⟩ := e.surjective y
    exact congrArg e (l a k)
  rintro ⟨y,k,l⟩
  obtain ⟨x,rfl⟩ := e.surjective y
  exact ⟨x,k,fun a u => e.injective (l _ u)⟩

theorem parameter_iff (B : Seam d) (z : S.unop) :
    Parameter hm B z ↔ Universal.IsParameter (S:=S) B z := by
  unfold Parameter Universal.IsParameter
  apply forall_congr'
  intro T
  apply forall_congr'
  intro f
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  apply forall_congr'
  intro _
  exact iff_congr (unique_via_equiv (points hm d f)
    (fun p => NodeAt p (B.pull f.unop.hom.toRingHom) x y)) Iff.rfl

theorem unique_parameter (B : Seam d) : ∃! t, Parameter hm B t := by
  simp only [parameter_iff]
  exact Universal.unique_parameter (S:=S) B

theorem large (B : Seam d) : 2 ≤ m := by
  have e := B.ij
  omega

end FamilyOf

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
