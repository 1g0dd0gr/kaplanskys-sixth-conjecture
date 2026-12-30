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

public import LeanK6.Divisibility.DiagonalObject.Bend
public import LeanK6.Divisibility.PrimeValuations.BoundedPowers
public import LeanK6.Divisibility.PartialTraces.DenseValues
public import LeanK6.TensorNorms.Orthogonality.OrthogonalProjection

public section

/-! # The bounded monoid of equivariant endomorphisms -/

noncomputable section
namespace LeanK6.TraceBounds.Stage
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ultra LeanK6.Orthogonal LeanK6.TracePairing LeanK6.PartialTrace
set_option maxHeartbeats 260000

variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra (Local p) H] {b : Basis ι (Local p) H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {M : Forgotten b hb} (R : M.Ribbon hs)
local notation "K" => Local p

include R in
theorem Bound.boundedMonoid (X : Tag b hb) (T : Matrix X.V X.V K)
    (hT : Bound M X X T 0) : InBoundedMonoid (finitePart (ν p)) T := by
  let S : Submonoid (Matrix X.V X.V K) :=
    { carrier := {f | Bound M X X f 0}
      one_mem' := R.ident X.form
      mul_mem' := fun ha hd => Bound.after ha hd }
  obtain ⟨B,hB⟩ := (M.norm X.form X.form).basis
    (fun x r h => local_spherical p x r h) (ν_surjective p)
  refine ⟨S,hT,_,(fun j => (B j).val),?_⟩
  intro f hf
  obtain ⟨hf,hn⟩ := (show Bound M X X f 0 from hf)
  let g : arrows X.act X.act := ⟨f,hf⟩
  refine ⟨B.repr g, (fun i => ?_), ?_⟩
  · exact (atLeast_finitePart_iff (ν p) _ 0).mpr (by simpa using (hB g 0).mp hn i)
  · have h := congrArg (fun z : arrows X.act X.act => z.val) (B.sum_repr g)
    simpa only [Submodule.coe_sum,Submodule.coe_smul] using h.symm

end LeanK6.TraceBounds.Stage
