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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionRead

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered

namespace Contraction

open Models Universal RootComparison.Etale

variable {A B : SchemeOver} {m : ℕ} {X Y Z : Site}
variable {p : A ⟶ B} {s : Option (Fin m) → (B ⟶ A)}

namespace System.Selection

variable {C : System p s} {u : space X ⟶ A} {d : Data m X.unop}
variable (a : C.Selection u)

theorem eval (D : Distance m) (h : a.grid.data.Rel d) :
    Components.eval D.ne (Data.Moving.point (a.extra.moving.rebase h)) = PLine.mk (a.val D) := by
  rw [Components.eval_point]
  apply PLine.eq.mpr
  simp only [Homogeneous.Agree,Components.coordinate,Data.Moving.rebase,Grid.Extra.moving,
    Grid.Extra.point_of_ne _ D.ne,extra]

theorem moving_rebase (h : a.grid.data.Rel d) :
    C.comparison.moving u = (embed d (Data.Moving.point (a.extra.moving.rebase h))).val := by
  rw [embed_point]
  exact a.moving_eq.trans ((represent_iff _ _).mpr ⟨h,(a.extra.moving.rebase_match h).symm⟩)

theorem eval_of_moving (q : Data.Curve d)
    (h : C.comparison.moving u = (embed d q).val) (D : Distance m) :
    Components.eval D.ne q = PLine.mk (a.val D) := by
  obtain ⟨t,rfl⟩ := Quotient.exists_rep q
  have e := (represent_iff (S:=X) a.extra.moving t).mp (a.moving_eq.symm.trans h)
  have g : Data.Moving.point t = Data.Moving.point (a.extra.moving.rebase e.1) :=
    Data.Moving.point_eq.mpr e.2.symm
  change Components.eval D.ne (Data.Moving.point t) = _
  rw [g,a.eval]

theorem evaluation (h : C.comparison.base (u ≫ p) = global d) :
    ∃ q : Data.Curve d, C.comparison.moving u = (embed d q).val ∧
      ∀ D : Distance m, Components.eval D.ne q = PLine.mk (a.val D) := by
  have hd := global_iff.mp (a.base_eq.symm.trans h)
  exact ⟨Data.Moving.point (a.extra.moving.rebase hd),a.moving_rebase hd,fun D => a.eval D hd⟩

end System.Selection

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
