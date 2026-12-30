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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocNatural
public import LeanK6.Moduli.RootStacks.BoundaryGerbes.GerbeBand

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 73000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical CategoryTheory.Prod
variable {S T U V : Site}
open Algebraic RootAlgebra Clutching
open LeanK6.PeriodMaps.Spheres
namespace Gerbe
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open Framed Moduli Moduli.Grafted Sew Sew.Band

abbrev value {X : On m r S} (p : X ⟶ X) (k : Index m) : S.unopˣ :=
  (Ratios.Line.inertia p k).val

theorem value_ext {X : On m r S} {p q : X ⟶ X} (h : ∀ k, value p k = value q k) : p = q :=
  Ratios.Line.inertia_ext (fun k => Subtype.ext (h k))

variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
    (J : Join t s n a)


abbrev result (X : On t r S) (Y : On s r S) : On n r S :=
  (project J r S).obj (X,Y)

def twist (X : On t r S) (Y : On s r S) (z : rootsOfUnity r S.unop) :
    result J X Y ⟶ result J X Y :=
  (project J r S).map (rotation (some ⟨a,J.mark⟩) z X ×ₘ 𝟙 Y)

theorem role_twist {M : Type} [CommMonoid M] (z : M) (k : Index n) :
    (line J k).role.eval (fun i => if i = left J then z else 1) (fun _ => 1) =
      if k = node J then z else 1 := by
  by_cases h : k = node J
  · subst k
    rw [node_role, Role.eval,ite_eq_left rfl,ite_eq_left rfl,mul_one]
  rw [ite_eq_right h]
  rcases relevant J k with h'|⟨i,b,rfl⟩|⟨j,b,rfl⟩|w
  · exact (h h').elim
  · rw [left_role J _ b,Role.eval,ite_eq_right b]
  · rw [right_role J _ b,Role.eval]
  · rw [w,Role.eval]

end Gerbe

end LeanK6.Divisibility.RootComparison.Etale
end
