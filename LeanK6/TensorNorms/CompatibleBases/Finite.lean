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

public import LeanK6.TensorNorms.CompatibleBases.Generator
public import LeanK6.TensorNorms.CompatibleBases.Gap

/-! # Trace gap and the value of each simple identity in the finite systems -/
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

variable (z : S → ℕ → (PadicAlgCl p)ˣ)

open LeanK6.Orthogonal

abbrev finiteNorm (g : T.Stage) (u v : W S) :=
  coordNorm (localValue p) (T.basis g u v)

variable {T G} (D : T.Good N G)
include D

theorem Good.finite_gap (u v : W S) :
    ∀ᶠ n in atTop, PairingGap (localValue p) (T.finiteNorm (G n) u v) (T.finiteNorm (G n) v u)
      (T.traceIso u v) (localValue p (N : k) + localValue p (N : k)) := by
  filter_upwards [D.pairs u v,D.inverses u v] with n hn hi
  exact (coordinate (localValue p) (T.basis (G n) u v)).square_gap
    (coordinate (localValue p) (T.basis (G n) v u)) (T.traceIso u v) (N : k)
    (fun j i => hn i j) (fun i j => by rw [Basis.coe_dualBasis]; exact hi i j)

theorem Good.identity_value (a : S) :
    ∀ᶠ n in atTop, T.finiteNorm (G n) (.atom a) (.atom a)
      ⟨1,Maps.ident (T.X (.atom a))⟩ = 0 := by
  obtain ⟨i,_⟩ := generator_index (T := T) (a := a) (v := .atom a) (Iso.refl (T.L a))
  let u := W.atom a
  let e : T.hom u u := ⟨1,Maps.ident (T.X u)⟩
  filter_upwards [D.ident u,D.composition u u u] with n he hc
  obtain ⟨_,hi⟩ := he
  let B := T.basis (G n) u u
  have hB := coordinate (localValue p) B
  have eq : (compose (T.X u) (T.X u) (T.X u)).flip (B i) e = B i :=
    Subtype.ext (Matrix.one_mul _)
  have h := hB.contraction hB.norm
    ((compose (T.X u) (T.X u) (T.X u)).flip (B i))
    (fun j => (hB _ 0).mpr (hc j i)) e
  rw [eq,hB.unit] at h
  exact le_antisymm h ((hB e 0).mpr hi)

 
end LeanK6.Simple.Data
