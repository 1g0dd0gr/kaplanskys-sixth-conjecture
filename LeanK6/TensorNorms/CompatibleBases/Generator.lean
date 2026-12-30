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

public import LeanK6.TensorNorms.CompatibleBases.Scaled
public import LeanK6.TensorNorms.CompatibleBases.Scale

/-! # Lattice generators of the one-dimensional Hom-spaces -/
@[expose] public section
noncomputable section
namespace LeanK6.Simple.Data
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.Ribbon LeanK6.Exhaust LeanK6.Tower Module Matrix Filter
open LeanK6.IntegralTensors.Orbit
open scoped Kronecker
open LeanK6.Flag.TensorSlots

attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

variable {p : ℕ} [Fact p.Prime] {H ι S : Type} [Ring H] [HopfAlgebra (PadicAlgCl p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (PadicAlgCl p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H))}
    [Fintype S] [DecidableEq S] (T : Data b hb hs S) {N : ℕ} (G : ℕ → T.Stage)

local notation "k" => PadicAlgCl p

variable {T G} {a : S} {v : W S}

theorem basis_scalar (q : Iso (T.L a) (T.X v)) (g : T.Stage) (i : T.Idx (.atom a) v) :
    ∃ z : kˣ, (T.basis g (.atom a) v i).val = (z : k) • q.f := by
  obtain ⟨z,hz⟩ := T.family.iso_scalar a q _ (T.basis g (.atom a) v i).property
  have hn : z ≠ 0 := by
    intro e
    exact (T.basis g (.atom a) v).ne_zero i (Subtype.ext (hz.trans (by rw [e,zero_smul]; rfl)))
  exact ⟨Units.mk0 z hn,hz⟩

theorem generator_index (q : Iso (T.L a) (T.X v)) :
    ∃ i : T.Idx (.atom a) v, ∀ j, j = i := by
  classical
  have h : Nontrivial (T.hom (.atom a) v) :=
    ⟨⟨⟨q.f,q.hf⟩,0,fun e => T.family.iso_ne a q (congrArg Subtype.val e)⟩⟩
  have hn : 0 < T.size (.atom a) v := Module.finrank_pos
  let i : T.Idx (.atom a) v := ⟨0,hn⟩
  let g : T.Stage := fun _ => Change.id _ _
  let B := T.basis g (.atom a) v
  refine ⟨i,fun j => ?_⟩
  obtain ⟨z,hz⟩ := basis_scalar (T := T) q g i
  obtain ⟨r,hr⟩ := basis_scalar (T := T) q g j
  have he : B j = ((r : k) * (↑(z⁻¹) : k)) • B i := by
    apply Subtype.ext
    change (B j).val = ((r : k) * (↑(z⁻¹) : k)) • (B i).val
    rw [hr,hz,smul_smul,mul_assoc,Units.inv_mul,mul_one]
  by_contra hne
  have hh := congrArg (B.coord j) he
  simp [Basis.coord_apply,Basis.repr_self_apply,Ne.symm hne] at hh

variable (D : T.Good N G) (hN : N ≠ 0)

include D hN in
theorem generator (q : Iso (T.L a) (T.X v)) : ∃ s, T.Scaled G (.atom a) v q s := by
  obtain ⟨i,hi⟩ := generator_index (T := T) q
  choose s hs' using fun n => basis_scalar (T := T) q (G n) i
  refine ⟨s,(Bound.basic G (.atom a) v i).congr hs',?_⟩
  apply Bound.of_trace D hN (fun n => (Maps _ _).smul_mem _ q.hg)
  intro j
  rw [hi j]
  refine (Bdd.const (Fintype.card (T.X (.atom a)).V : k)).congr (Eventually.of_forall fun n => ?_)
  rw [hs',Matrix.smul_mul,Matrix.mul_smul,q.gf,smul_smul,Units.inv_mul,one_smul,trace_one]

end LeanK6.Simple.Data
