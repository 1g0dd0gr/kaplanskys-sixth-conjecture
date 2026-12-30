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

public import LeanK6.TensorNorms.TensorTrees.Bridge
public import LeanK6.TensorNorms.TensorTrees.Grafted

/-! # Grafting commutes with passage to the limit -/
@[expose] public section
noncomputable section
namespace LeanK6.Tree
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Module Matrix
open LeanK6.Simple LeanK6.Exhaust LeanK6.Structure LeanK6.Rigidity LeanK6.Ultra LeanK6.Tower
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra copies Copies.product Copies.singleton Copies.family Copies.flip Copies.together
set_option maxHeartbeats 180000
set_option maxRecDepth 4500

variable {p : ℕ} [Fact p.Prime] {S H J ι : Type}
    [Ring H] [HopfAlgebra (PadicAlgCl p) H] [Ring J] [HopfAlgebra (Local p) J]
    [Fintype ι] [DecidableEq ι] {t : Table ι} [Fintype S] [DecidableEq S]
    {b : Basis ι (PadicAlgCl p) H} {c : Basis ι (Local p) J}
    (hb : Fits b t) (hc : Fits c t)
    (hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H)))
    (hs' : Function.Involutive (HopfAlgebra.antipode (Local p) (A := J)))
    (L : S → Letter.{0} t (read b)) (L' : S → Letter.{0} t (read c))
    (D : Shape S) (F : Rules S)
local notation "k" => PadicAlgCl p
local notation "K" => Local p

namespace Bridge
variable {hb hc hs hs' L L' D F} (R : Bridge hb hc hs hs' L L' D F)
local notation "X" => W.obj hs L hb
local notation "Y" => W.obj hs' L' hc


variable {R} {u v w z : W S}

theorem Rel.tensor {f : ℕ → Matrix (X v).V (X u).V k} {f' : ℕ → Matrix (X z).V (X w).V k}
    {g : Matrix (Y v).V (Y u).V K} {g' : Matrix (Y z).V (Y w).V K}
    (h : R.Rel u v f g) (h' : R.Rel w z f' g') :
    R.Rel (u.tensor w) (v.tensor z) (fun n => f n ⊗ₖ f' n) (g ⊗ₖ g') := by
  refine ⟨fun n => Maps.tensor b hb (h.mem n) (h'.mem n),Maps.tensor c hc h.mem' h'.mem',
    fun d t t' => ?_⟩
  obtain ⟨a',c',i,j,l⟩ := t
  obtain ⟨a,c,r,s,m⟩ := t'
  by_cases ha : a = a'
  · subst a'
    by_cases he : c = c'
    · subst c'
      have hδ := Block.delta (l = m) (fun n => (R.stage n).tri.dual a c d l m)
        (R.limit.tri.dual a c d l m)
      have h₀ := ((h.parts a i r).tensor (h'.parts c j s)).sandwich
        (fun n => (R.stage n).tri.u a c d m) (fun n => (R.stage n).tri.p a c d l)
        (R.limit.tri.u a c d m) (R.limit.tri.p a c d l) hδ
      apply h₀.congr
      · intro n
        exact (Frame.graft_part (R.stage n).family (R.stage n).branch (R.start n u) (R.start n w)
          (R.start n v) (R.start n z) (f := f n) (g := f' n) d a c a c i j l r s m).symm
      · exact (Frame.graft_part R.limit.family R.limit.branch (R.finish u) (R.finish w)
          (R.finish v) (R.finish z) (f := g) (g := g') d a c a c i j l r s m).symm
    · apply Block.zero
      · intro n
        exact Frame.graft_right (R.stage n).family (R.stage n).branch (R.start n u) (R.start n w)
          (R.start n v) (R.start n z) (f := f n) (h'.mem n) d a c a c' he i j l r s m
      · exact Frame.graft_right R.limit.family R.limit.branch (R.finish u) (R.finish w)
          (R.finish v) (R.finish z) (f := g) h'.mem' d a c a c' he i j l r s m
  · apply Block.zero
    · intro n
      exact Frame.graft_left (R.stage n).family (R.stage n).branch (R.start n u) (R.start n w)
        (R.start n v) (R.start n z) (g := f' n) (h.mem n) d a c a' c' ha i j l r s m
    · exact Frame.graft_left R.limit.family R.limit.branch (R.finish u) (R.finish w)
        (R.finish v) (R.finish z) (g := g') h.mem' d a c a' c' ha i j l r s m

end Bridge
end LeanK6.Tree
