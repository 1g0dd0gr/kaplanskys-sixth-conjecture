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

public import LeanK6.TensorNorms.CompatibleBases.Contract
public import LeanK6.TensorNorms.FiniteSubsets.Witness

/-! # Uniform denominator bounds relative to the finite lattice bases -/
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
set_option maxHeartbeats 95000
set_option maxRecDepth 4000

variable {p : ℕ} [Fact p.Prime] {H ι S : Type} [Ring H] [HopfAlgebra (PadicAlgCl p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (PadicAlgCl p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H))}
    [Fintype S] [DecidableEq S] (T : Data b hb hs S) {N : ℕ} (G : ℕ → T.Stage)

local notation "k" => PadicAlgCl p

abbrev Mat (u v : W S) := Matrix (T.X v).V (T.X u).V k
abbrev baseSeq (u v : W S) := fun n => T.basis (G n) u v

structure Bound (u v : W S) (f : ℕ → T.Mat u v) : Prop where
  mem : ∀ n, f n ∈ Maps (T.X u) (T.X v)
  coords : BVec (T.baseSeq G u v) (fun n => ⟨f n,mem n⟩)

variable {T G} {u v w z : W S} {f : ℕ → T.Mat u v}

theorem supported.bound {a : T.Mat u v} (h : T.supported G u v a) :
    T.Bound G u v (fun _ => a) := by
  obtain ⟨n,hm,_⟩ := h.exists
  refine ⟨fun _ => hm,fun i => Bdd.integral ?_⟩
  filter_upwards [h] with m hm'
  obtain ⟨_,hi⟩ := hm'
  exact hi i

namespace Bound

theorem basic (G : ℕ → T.Stage) (u v : W S) (i : T.Idx u v) :
    T.Bound G u v (fun n => (T.basis (G n) u v i).val) :=
  ⟨fun n => (T.basis (G n) u v i).property,BVec.basic _ i⟩

theorem smul {s : ℕ → k} (h : T.Bound G u v f) (hs' : Bdd s) :
    T.Bound G u v (fun n => s n • f n) :=
  by
    let x : ℕ → T.hom u v := fun n => ⟨f n,h.mem n⟩
    refine ⟨fun n => (Maps (T.X u) (T.X v)).smul_mem (s n) (h.mem n),?_⟩
    have he : (fun n => (⟨s n • f n, (Maps (T.X u) (T.X v)).smul_mem (s n) (h.mem n)⟩ : T.hom u v)) =
        (fun n => s n • x n) := by
      funext n
      exact Subtype.ext (Submodule.coe_smul_of_tower (s n) (x n)).symm
    rw [he]
    exact BVec.smul (A := T.baseSeq G u v) (x := x) hs' h.coords

theorem fixed (h : T.Bound G u v f) (s : k) :
    T.Bound G u v (fun n => s • f n) := h.smul (Bdd.const s)

theorem congr (h : T.Bound G u v f) {a : ℕ → T.Mat u v} (he : ∀ n, f n = a n) :
    T.Bound G u v a := (funext he : f = a) ▸ h

variable (D : T.Good N G)

include D

theorem comp {a : ℕ → T.Mat v w} (ha : T.Bound G v w a) (hf : T.Bound G u v f) :
    T.Bound G u w fun n => a n * f n := by
  refine ⟨fun n => Maps.comp (ha.mem n) (hf.mem n),?_⟩
  refine BVec.binary (A := T.baseSeq G v w) (B := T.baseSeq G u v) (C := T.baseSeq G u w)
    (x := fun n => ⟨a n,ha.mem n⟩) (y := fun n => ⟨f n,hf.mem n⟩)
    (fun _ => compose (T.X u) (T.X v) (T.X w)) ?_ ha.coords hf.coords
  exact fun i j r => Bdd.integral ((D.composition u v w).mono fun _ h => h i j r)

theorem tensor {a : ℕ → T.Mat w z} (hf : T.Bound G u v f) (ha : T.Bound G w z a) :
    T.Bound G (u.tensor w) (v.tensor z) fun n => f n ⊗ₖ a n := by
  refine ⟨fun n => Maps.tensor b hb (hf.mem n) (ha.mem n),?_⟩
  refine BVec.binary (A := T.baseSeq G u v) (B := T.baseSeq G w z) (C := T.baseSeq G (u.tensor w) (v.tensor z))
    (x := fun n => ⟨f n,hf.mem n⟩) (y := fun n => ⟨a n,ha.mem n⟩)
    (fun _ => tensorMap hb (T.X u) (T.X v) (T.X w) (T.X z)) ?_ hf.coords ha.coords
  exact fun i j r => Bdd.integral ((D.tensors u v w z).mono fun _ h => h i j r)

theorem trace {a : ℕ → T.Mat v u} (ha : T.Bound G v u a) (hf : T.Bound G u v f) :
    Bdd fun n => Matrix.trace (a n * f n) := by
  refine BVec.pair (A := T.baseSeq G u v) (B := T.baseSeq G v u)
    (x := fun n => ⟨f n,hf.mem n⟩) (y := fun n => ⟨a n,ha.mem n⟩) (T.traceIso u v) ?_ hf.coords ha.coords
  exact fun i j => Bdd.integral ((D.pairs u v).mono fun _ h => h i j)

theorem of_trace (hN : N ≠ 0) (hm : ∀ n, f n ∈ Maps (T.X u) (T.X v))
    (ht : ∀ i, Bdd fun n => Matrix.trace (f n * (T.basis (G n) v u i).val)) :
    T.Bound G u v f :=
  ⟨hm,BVec.trace_gap (A := T.baseSeq G v u) (B := T.baseSeq G u v) (y := fun n => ⟨f n,hm n⟩) N hN (T.traceIso v u) (D.inverses v u) ht⟩

end Bound

end LeanK6.Simple.Data
