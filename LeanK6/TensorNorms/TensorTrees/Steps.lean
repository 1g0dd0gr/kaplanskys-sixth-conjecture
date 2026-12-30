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

public import LeanK6.TensorNorms.TensorTrees.Setup
public import LeanK6.TensorNorms.TensorTrees.Components

/-! # Leaf, sum, dual and trivalent steps in the recursion -/
@[expose] public section
noncomputable section
namespace LeanK6.Tree
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Simple LeanK6.Fusion LeanK6.Exhaust LeanK6.Rigidity LeanK6.Structure
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra LeanK6.Flag.TensorSlots.State.sumWord copies Copies.product Copies.singleton Copies.flip Copies.family Copies.together
set_option maxHeartbeats 200000

variable {S K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} [Fintype S] [DecidableEq S]
    (hb : Fits b t) (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (L : S → Letter.{0} t (read b)) (D : Shape S) (F : Rules S)

namespace Setup
variable {hb hs L D F} (P : Setup hb hs L D F)

local notation "X" => W.obj hs L hb

theorem unit_u : (P.atWord .unit).u D.unit ⟨rfl⟩ = P.eta.f := rfl
theorem unit_p : (P.atWord .unit).p D.unit ⟨rfl⟩ = P.eta.g := rfl
theorem atom_u (a : S) : (P.atWord (.atom a)).u a ⟨rfl⟩ =
    (↑((P.z a)⁻¹) : K) • (1 : Matrix (L a).V (L a).V K) := rfl
theorem atom_p (a : S) : (P.atWord (.atom a)).p a ⟨rfl⟩ =
    (P.z a : K) • (1 : Matrix (L a).V (L a).V K) := rfl

theorem join_u (u v : W S) (a c d : S)
    (i : (copies D F u).I a) (j : (copies D F v).I c) (l : Fin (F.n (a,c,d))) :
    (P.atWord (u.tensor v)).u d ⟨a,c,i,j,l⟩ =
      ((P.atWord u).u a i ⊗ₖ (P.atWord v).u c j) * P.tri.u a c d l := rfl

theorem join_p (u v : W S) (a c d : S)
    (i : (copies D F u).I a) (j : (copies D F v).I c) (l : Fin (F.n (a,c,d))) :
    (P.atWord (u.tensor v)).p d ⟨a,c,i,j,l⟩ =
      P.tri.p a c d l * ((P.atWord u).p a i ⊗ₖ (P.atWord v).p c j) := rfl

theorem sum_u {r : ℕ} (u : Fin r → W S) (a : S) (i : Fin r) (j : (copies D F (u i)).I a) :
    (P.atWord (.sum u)).u a ⟨i,j⟩ =
      insertCell (fun i => X (u i)) i * (P.atWord (u i)).u a j := rfl

theorem sum_p {r : ℕ} (u : Fin r → W S) (a : S) (i : Fin r) (j : (copies D F (u i)).I a) :
    (P.atWord (.sum u)).p a ⟨i,j⟩ =
      (P.atWord (u i)).p a j * removeCell (fun i => X (u i)) i := rfl

abbrev qf (a : S) : Matrix (L a).V (L (D.dual a)).V K := (P.q a).f
abbrev qg (a : S) : Matrix (L (D.dual a)).V (L a).V K := (P.q a).g

theorem dual_u (u : W S) (a : S) (j : (copies D F u).I (D.dual a)) :
    (P.atWord u.dual).u a j = ((P.atWord u).p (D.dual a) j)ᵀ * (P.qf a)ᵀ := rfl

theorem dual_p (u : W S) (a : S) (j : (copies D F u).I (D.dual a)) :
    (P.atWord u.dual).p a j = (P.qg a)ᵀ * ((P.atWord u).u (D.dual a) j)ᵀ := rfl

end Setup
end LeanK6.Tree
