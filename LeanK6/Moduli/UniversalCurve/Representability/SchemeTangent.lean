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
set_option maxHeartbeats 175000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered RootComparison.Etale

namespace Universal

open Models

variable {m : ℕ}

section

variable {S : Site} (hm : 2 ≤ m) (d : Data m S.unop) (i : Option (Fin m))

abbrev SchemeTangent :=
  {u : space (dual S) ⟶ Models.C m //
    u ≫ Models.projection hm = send (scalarSection S) ≫ FamilyOf.base (X:=S) hm d ∧
    send (zeroSection S) ≫ u = FamilyOf.base (X:=S) hm d ≫ Models.marking hm i}

def schemeTangentEquiv :
    MarkedTangent (S:=S) d i ≃ SchemeTangent (S:=S) hm d i where
  toFun v := by
    refine ⟨(Models.sections hm (dual S)).symm v.val.val,?_,?_⟩
    · apply (Models.classify hm _).injective
      rw [Models.projects,Equiv.apply_symm_apply,FamilyOf.along]
      exact v.val.property
    apply (Models.sections hm S).injective
    rw [Models.natural,Equiv.apply_symm_apply,Models.marked,FamilyOf.base,Equiv.apply_symm_apply]
    exact congrArg Subtype.val v.property
  invFun u := by
    refine ⟨⟨Models.sections hm (dual S) u.val,?_⟩,?_⟩
    · rw [← Models.projects,u.property.1,FamilyOf.along]
      rfl
    apply Subtype.ext
    change restrict (zeroSection S) (Models.sections hm (dual S) u.val) =
      mark i (global (S:=S) d)
    rw [← Models.natural,u.property.2,Models.marked,FamilyOf.base,Equiv.apply_symm_apply]
  left_inv v := Subtype.ext (Subtype.ext ((Models.sections hm (dual S)).apply_symm_apply v.val.val))
  right_inv u := Subtype.ext ((Models.sections hm (dual S)).symm_apply_apply u.val)

variable {d i} {A : Distance m}

def schemeTangentFrame (h : Data.Moving.At d i A) : S.unop ≃ SchemeTangent (S:=S) hm d i :=
  (tangentFrame (S:=S) h).trans (schemeTangentEquiv hm d i)

end

variable {R : Type} [CommRing R] [Algebra ℂ R] {d : Data m R}
variable {C D : Tree m} {hm : 2 ≤ m}

def atSection (a : d.Frames hm C) (b : d.Frames hm D) (i : Option (Fin m)) : R ≃ R :=
  (schemeTangentFrame (S:=spec R) hm (a i)).trans
    (schemeTangentFrame (S:=spec R) hm (b i)).symm

theorem atSection_eq (a : d.Frames hm C) (b : d.Frames hm D) (i : Option (Fin m)) (u : R) :
    atSection a b i u = Data.atMarking a b i u := by
  simp only [atSection,schemeTangentFrame,Equiv.trans_apply,
    Equiv.symm_trans_apply,Equiv.symm_apply_apply]
  exact transition (S:=spec R) (a i) (b i) u

end Universal

end LeanK6.Divisibility.RootAlgebra.Ratios
end
