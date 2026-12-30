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

public import LeanK6.TensorNorms.CompatibleBases.Fitted

/-! # Submultiplicativity and integrality on the simultaneous lattices -/
@[expose] public section
noncomputable section
namespace LeanK6.Simple.Data
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Module Matrix
open LeanK6.Tree LeanK6.Exhaust LeanK6.Structure LeanK6.Rigidity LeanK6.Ultra LeanK6.Tower
open LeanK6.Orthogonal LeanK6.IntegralTensors LeanK6.AllWords Filter
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
set_option maxHeartbeats 225000
set_option maxRecDepth 5000

variable {p : ℕ} [Fact p.Prime] {S H J ι : Type}
    [Ring H] [HopfAlgebra (PadicAlgCl p) H] [Ring J] [HopfAlgebra (Local p) J]
    [Fintype ι] [DecidableEq ι] {t : Table ι} [Fintype S] [DecidableEq S]
    {b : Basis ι (PadicAlgCl p) H} {c : Basis ι (Local p) J}
    {hb : Fits b t} {hc : Fits c t}
    {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H))}
    {hs' : Function.Involutive (HopfAlgebra.antipode (Local p) (A := J))}
    {L' : S → Letter.{0} t (read c)} {D : Shape S} {F : Rules S}
    {N : ℕ} (T : Data b hb hs S) (R : Bridge hb hc hs hs' T.L L' D F) (G : ℕ → T.Stage)

local notation "k" => PadicAlgCl p
local notation "K" => Local p
local notation "Y" => W.obj hs' L' hc

namespace Fitted
variable {T R G} (A : T.Fitted R G) (E : T.Good N G) (hN : N ≠ 0)

include E in
theorem composition (u v w : W S) (g : Maps (Y v) (Y w)) (f : Maps (Y u) (Y v)) :
    A.val v w g + A.val u v f ≤ A.val u w (compose (Y u) (Y v) (Y w) g f) := by
  apply limit_bilinear (A.basis v w) (A.basis u v) (A.basis u w) (compose (Y u) (Y v) (Y w))
  intro i j r
  have he := (A.basic v w i).comp (A.basic u v j)
  have hl := A.limit u w
    (f := fun n => compose (T.X u) (T.X v) (T.X w) (T.basis (G n) v w i) (T.basis (G n) u v j))
    (g := compose (Y u) (Y v) (Y w) (A.basis v w i) (A.basis u v j)) he
  exact (hl r).lift ((E.composition u v w).mono fun _ h => h i j r)

include E in
theorem tensor (u v w z : W S) (f : Maps (Y u) (Y v)) (g : Maps (Y w) (Y z)) :
    A.val u v f + A.val w z g ≤
      A.val (u.tensor w) (v.tensor z) (tensorMap hc (Y u) (Y v) (Y w) (Y z) f g) := by
  apply limit_bilinear (A.basis u v) (A.basis w z) (A.basis (u.tensor w) (v.tensor z))
    (tensorMap hc (Y u) (Y v) (Y w) (Y z))
  intro i j r
  have he := (A.basic u v i).tensor (A.basic w z j)
  have hl := A.limit (u.tensor w) (v.tensor z)
    (f := fun n => tensorMap hb (T.X u) (T.X v) (T.X w) (T.X z)
      (T.basis (G n) u v i) (T.basis (G n) w z j))
    (g := tensorMap hc (Y u) (Y v) (Y w) (Y z) (A.basis u v i) (A.basis w z j)) he
  exact (hl r).lift ((E.tensors u v w z).mono fun _ h => h i j r)

def system (A : T.Fitted R G) (E : T.Good N G) (hN : N ≠ 0) : AllWords.System c hc hs' L' N where
  hN := hN
  r := A.val
  norm u v := (coordinate (ν p) (A.basis u v)).norm
  gap := A.pairing E hN
  comp := A.composition E
  tensor := A.tensor E

theorem passes (u v : W S) {f : T.Mat u v} {g : Matrix (Y v).V (Y u).V K}
    (h : T.supported G u v f) (he : R.Rel u v (fun _ => f) g) :
    (A.system E hN).Support u v g := by
  refine ⟨he.mem', (coordinate (ν p) (A.basis u v) ⟨g,he.mem'⟩ 0).mpr fun i => ?_⟩
  have h' := A.limit u v (f := fun n => ⟨f,he.mem n⟩) (g := ⟨g,he.mem'⟩) he
  apply (h' i).integral
  filter_upwards [h] with n hn
  obtain ⟨_,hi⟩ := hn
  exact hi i

end Fitted
end LeanK6.Simple.Data
