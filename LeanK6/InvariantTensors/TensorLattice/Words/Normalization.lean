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

public import LeanK6.InvariantTensors.TensorLattice.Words.Exhaustion
public import LeanK6.TensorNorms.CompatibleBases.Duals

@[expose] public section

noncomputable section
namespace LeanK6.Divisibility.SimpleWords
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.Ribbon LeanK6.Exhaust Module Matrix Filter
open LeanK6.IntegralTensors.Orbit LeanK6.Simple
open LeanK6.Flag.TensorSlots LeanK6.TraceBounds.External
open scoped Kronecker

attribute [local implicit_reducible] Letter.tensor Letter.empty State.contra State.sumWord
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
set_option maxRecDepth 4500

variable {p : ℕ} [Fact p.Prime] {H ι S : Type} [Ring H] [HopfAlgebra (PadicAlgCl p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (PadicAlgCl p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H))}
    [Fintype S] (T : Data b hb hs S)

local notation "k" => PadicAlgCl p


open LeanK6.Tower
variable (z : Scale S p) (n : ℕ)

theorem charge_part (u : W S) (hu : Elementary u) (i : (blocks T u).I) :
    Data.charge z n ((blocks T u).word i) = Data.charge z n u := by
  induction u with
  | atom a => rfl
  | unit => rfl
  | tensor u v h g =>
    obtain ⟨l,j⟩ := i
    exact congrArg₂ (· * ·) (h hu.1 l) (g hu.2 j)
  | dual u h => exact congrArg Inv.inv (h hu i)
  | sum u h => exact hu.elim

omit [Fintype S] in
theorem charge_one (u : W S) : Data.charge (1 : Scale S p) n u = 1 := by
  induction u <;> simp_all [Data.charge]

def raised (G : ℕ → Stage T) : ℕ → T.Stage := lifts T (rescaled T z G)

theorem repr_raised (G : ℕ → Stage T) (u v : W S) (hu : Elementary u) (hv : Elementary v)
    (a : T.hom u v) (i : T.Idx u v) :
    (T.basis (raised T z G n) u v).repr a i =
      (T.basis (lifts T G n) u v).repr (dilate z n u v • a) i := by
  obtain ⟨⟨l,j,c⟩,rfl⟩ := ((blocks T u).number (blocks T v) (G n)).surjective i
  change (T.basis (expand T (rescale T z n (G n))) u v).repr a
      ((blocks T u).number (blocks T v) (rescale T z n (G n)) ⟨l,j,c⟩) =
    (T.basis (expand T (G n)) u v).repr _ ((blocks T u).number (blocks T v) (G n) ⟨l,j,c⟩)
  rw [repr_expand,repr_expand,repr_rescale,map_smul ((blocks T u).block (blocks T v) l j)]
  have he : dilate z n ((blocks T u).word l) ((blocks T v).word j) = dilate z n u v := by
    rw [dilate,charge_part T z n u hu,charge_part T z n v hv,dilate]
  exact congrArg (fun d : k => (basis T (G n) ((blocks T u).part l)
    ((blocks T v).part j)).repr (d • (blocks T u).block (blocks T v) l j a) c) he

theorem bound_raised {u v : W S} (hu : Elementary u) (hv : Elementary v)
    (G : ℕ → Stage T) (a : ℕ → T.Mat u v) (ha : ∀ n, a n ∈ Maps (T.X u) (T.X v))
    (h : T.Balanced (raised T 1 G) z u v a) :
    T.Bound (raised T z G) u v a := by
  refine ⟨ha,fun i => (h.coords i).congr ?_⟩
  apply Filter.Eventually.of_forall
  intro n
  let A : T.hom u v := ⟨a n,ha n⟩
  change (T.basis (raised T 1 G n) u v).repr (dilate z n u v • A) i =
    (T.basis (raised T z G n) u v).repr A i
  rw [repr_raised T 1 n G u v hu hv,repr_raised T z n G u v hu hv]
  simp only [dilate,charge_one,div_self',Units.val_one,one_smul]

variable [DecidableEq S]

theorem scaled_raised {u v : W S} (hu : Elementary u) (hv : Elementary v)
    (G : ℕ → Stage T) (q : Iso (T.X u) (T.X v)) (s : ℕ → kˣ)
    (h : T.Scaled (raised T 1 G) u v q s)
    (he : ∀ n, s n = Data.charge z n u / Data.charge z n v) :
    T.Scaled (raised T z G) u v q 1 := by
  have hf := Data.Balanced.scaled h he
  constructor
  · refine (bound_raised T z hu hv G (fun _ => q.f) (fun _ => q.hf) hf.1).congr ?_
    intro n
    simp
  · refine (bound_raised T z hv hu G (fun _ => q.g) (fun _ => q.hg) hf.2).congr ?_
    intro n
    simp

theorem weights_raised (G : ℕ → Stage T) (h : T.Weights (raised T 1 G) z) :
    T.Weights (raised T z G) 1 where
  unit := scaled_raised T z (u := .atom T.e) (v := .unit) trivial trivial G T.eta (z T.e)
    h.unit (fun n => by simp [Data.charge])
  dual a q := by
    have h' := scaled_raised T z (u := .atom (T.star a)) (v := .dual (.atom a)) trivial trivial
      G q (z a * z (T.star a)) (h.dual a q) (fun n => by
        simp [Data.charge,div_eq_mul_inv,mul_comm])
    simpa using! h'

theorem normalized {N : ℕ} (G : ℕ → Stage T) (h : ∀ z, T.Good N (raised T z G)) (hN : N ≠ 0) :
    ∃ z, T.Good N (raised T z G) ∧ T.Weights (raised T z G) 1 := by
  obtain ⟨z,hz⟩ := Data.weights (h 1) hN
  exact ⟨z,h z,weights_raised T z G hz⟩

def trivalent (G : ℕ → T.Stage) (n : ℕ) : T.Tris :=
  fun a c d => (T.basis (G n) (.atom d) (Data.product a c)).reindex (T.reindex a c d).symm

theorem selected_one (G : ℕ → T.Stage) (n : ℕ) : T.selected G 1 n = trivalent T G n := by
  funext a c d
  apply Basis.repr_injective
  apply LinearEquiv.ext
  intro x
  apply Finsupp.ext
  intro i
  simp [trivalent,Data.selected,Data.weight,Data.product]

end LeanK6.Divisibility.SimpleWords
