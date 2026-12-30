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

public import LeanK6.TensorNorms.FiniteSubsets.Spaces
public import LeanK6.TensorNorms.FiniteSubsets.Operations

/-! # Exhaustion of composition, tensor product and the two trace tests -/
@[expose] public section
noncomputable section
namespace LeanK6.Simple.Data
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.Ribbon LeanK6.Exhaust Module Matrix Filter
open LeanK6.IntegralTensors.Orbit
open scoped Kronecker

attribute [local implicit_reducible] Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

variable {p : ℕ} [Fact p.Prime] {H ι S : Type} [Ring H] [HopfAlgebra (PadicAlgCl p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (PadicAlgCl p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H))}
    [Fintype S] [DecidableEq S] (T : Data b hb hs S) (N : ℕ)

abbrev tasks := tests hs N T.colors

theorem constant_ok (u v : W S) {a : Matrix (T.X v).V (T.X u).V (PadicAlgCl p)}
    (hf : Free hs (T.frame u) (T.frame v) a) :
    ByStages (T.tasks N) fun G => T.supported G u v a := by
  have hm := T.legal hf
  have h := test_constant T.colors (u,v) ⟨a,hm⟩
    (Ribbon.Finite.constant (hs := hs) (N := N) (T.frame u) (T.frame v) a hm hf (T.standard u v))
  refine h.imp fun G hG => ?_
  exact hG.mono fun _ hh => ⟨hm,hh⟩

def composition (G : ℕ → T.Stage) : Prop :=
  ∀ u v w : W S, ∀ᶠ n in atTop, ∀ i j k,
    (T.basis (G n) u w).repr (compose (T.X u) (T.X v) (T.X w)
      (T.basis (G n) v w i) (T.basis (G n) u v j)) k ∈ integers p

def tensors (G : ℕ → T.Stage) : Prop :=
  ∀ u v w z : W S, ∀ᶠ n in atTop, ∀ i j k,
    (T.basis (G n) (u.tensor w) (v.tensor z)).repr
      (tensorMap hb (T.X u) (T.X v) (T.X w) (T.X z)
        (T.basis (G n) u v i) (T.basis (G n) w z j)) k ∈ integers p

def pairs (G : ℕ → T.Stage) : Prop :=
  ∀ u v : W S, ∀ᶠ n in atTop, ∀ i j,
    trace ((T.basis (G n) v u j).val * (T.basis (G n) u v i).val) ∈ integers p

def inverses (G : ℕ → T.Stage) : Prop :=
  ∀ u v : W S, ∀ᶠ n in atTop, ∀ i j, (N : PadicAlgCl p)^2 *
    (T.basis (G n) v u).repr ((T.traceIso u v).symm ((T.basis (G n) u v).coord i)) j ∈ integers p

theorem composition_ok : ByStages (T.tasks N) T.composition := by
  unfold composition
  apply ByStages.all
  intro u
  apply ByStages.all
  intro v
  apply ByStages.all
  intro w
  exact test_binary T.colors (v,w) (u,v) (u,w) (compose (T.X u) (T.X v) (T.X w))
    (Ribbon.Finite.comp (hs := hs) (N := N) (T.frame u) (T.frame v) (T.frame w)
      (T.standard v w) (T.standard u v) (T.standard u w))

theorem tensor_ok : ByStages (T.tasks N) T.tensors := by
  unfold tensors
  apply ByStages.all
  intro u
  apply ByStages.all
  intro v
  apply ByStages.all
  intro w
  apply ByStages.all
  intro z
  exact test_binary T.colors (u,v) (w,z) (u.tensor w,v.tensor z)
    (tensorMap hb (T.X u) (T.X v) (T.X w) (T.X z))
    (Ribbon.Finite.tensor (hs := hs) (N := N) (T.frame u) (T.frame v) (T.frame w) (T.frame z)
      (T.standard u v) (T.standard w z) (T.standard (u.tensor w) (v.tensor z)))

theorem pair_ok : ByStages (T.tasks N) T.pairs := by
  unfold pairs
  apply ByStages.all
  intro u
  apply ByStages.all
  intro v
  exact test_pair T.colors (u,v) (v,u) (pairing (T.X u) (T.X v)).flip
    (Ribbon.Finite.pair (hs := hs) (N := N) (T.frame u) (T.frame v) (T.standard u v) (T.standard v u))

theorem inverse_ok : ByStages (T.tasks N) (T.inverses N) := by
  unfold inverses
  apply ByStages.all
  intro u
  apply ByStages.all
  intro v
  exact test_inverse T.colors (u,v) (v,u) (T.traceIso u v)
    (Ribbon.Finite.inverse (hs := hs) (N := N) (T.frame u) (T.frame v) (T.standard u v) (T.standard v u)
      (T.traceIso u v) (T.traceIso_apply u v))

end LeanK6.Simple.Data
