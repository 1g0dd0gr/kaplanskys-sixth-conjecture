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

public import LeanK6.TensorNorms.FiniteSubsets.Arity
public import LeanK6.TensorNorms.FiniteSubsets.Bilinear

/-! # Simultaneous tests on overlapping sets of colors -/
@[expose] public section
noncomputable section
namespace LeanK6.Exhaust
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.IntegralTensors.Orbit LeanK6.Ribbon LeanK6.Structure Module Matrix Filter

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {I : Type} {p : ℕ} [Fact p.Prime] {H ι : Type} [Ring H] [HopfAlgebra (PadicAlgCl p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (PadicAlgCl p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H))}
    {N : ℕ} (C : I → Color b hb)

abbrev Hom (l : I) := ↥(Maps (C l).X (C l).Y)

def lattice (g : Env C) (l : I) : Basis (Fin (dim C l)) (PadicAlgCl p) (Hom C l) :=
  changed (C l).B (g l)

theorem test_constant (l : I) (a : Hom C l)
    (h : Ribbon.Finite hs N [] [C l] (fun x _ => (C l).B.repr a (x 0))) :
    ByStages (tests hs N C) fun g => ∀ᶠ n in atTop, ∀ z,
      (lattice C (g n) l).repr a z ∈ integers p := by
  classical
  apply ByStages.operation (fun g => ∀ z, (lattice C g l).repr a z ∈ integers p)
  refine ⟨{l},fun T hT => ?_⟩
  let l' : T := ⟨l,hT (by simp)⟩
  let d := fun i : T => dim C i.val
  refine ⟨⟨[],[l'],fun x _ => (C l).B.repr a (x 0),h⟩,fun g hg z => ?_⟩
  rw [lattice,changed_repr,← act_nil_one d (fun i => (g i.val).mat true)
    (fun i => (g i.val).mat false) l' (fun w => (C l).B.repr a w) z]
  exact hg _ _

theorem test_binary (i j l : I)
    (F : Hom C i →ₗ[PadicAlgCl p] Hom C j →ₗ[PadicAlgCl p] Hom C l)
    (h : Ribbon.Finite hs N [C i,C j] [C l]
      (fun x y => (C l).B.repr (F ((C i).B (y 0)) ((C j).B (y 1))) (x 0))) :
    ByStages (tests hs N C) fun g => ∀ᶠ n in atTop, ∀ x y z,
      (lattice C (g n) l).repr (F (lattice C (g n) i x) (lattice C (g n) j y)) z ∈ integers p := by
  classical
  apply ByStages.operation (fun g => ∀ x y z,
    (lattice C g l).repr (F (lattice C g i x) (lattice C g j y)) z ∈ integers p)
  refine ⟨{i,j,l},fun T hT => ?_⟩
  let i' : T := ⟨i,hT (by simp)⟩
  let j' : T := ⟨j,hT (by simp)⟩
  let l' : T := ⟨l,hT (by simp)⟩
  let d := fun i : T => dim C i.val
  let a := fun w r s => (C l).B.repr (F ((C i).B r) ((C j).B s)) w
  refine ⟨⟨[i',j'],[l'],fun x y => a (x 0) (y 0) (y 1),h⟩,fun g hg x y z => ?_⟩
  unfold lattice
  rw [changed_binary,← act_two_one d (fun i => (g i.val).mat true)
    (fun i => (g i.val).mat false) i' j' l' a x y z]
  exact hg _ _

theorem test_pair (i j : I)
    (F : Hom C i →ₗ[PadicAlgCl p] Hom C j →ₗ[PadicAlgCl p] PadicAlgCl p)
    (h : Ribbon.Finite hs N [C i,C j] []
      (fun _ y => F ((C i).B (y 0)) ((C j).B (y 1)))) :
    ByStages (tests hs N C) fun g => ∀ᶠ n in atTop, ∀ x y,
      F (lattice C (g n) i x) (lattice C (g n) j y) ∈ integers p := by
  classical
  apply ByStages.operation (fun g => ∀ x y, F (lattice C g i x) (lattice C g j y) ∈ integers p)
  refine ⟨{i,j},fun T hT => ?_⟩
  let i' : T := ⟨i,hT (by simp)⟩
  let j' : T := ⟨j,hT (by simp)⟩
  let d := fun i : T => dim C i.val
  let a := fun r s => F ((C i).B r) ((C j).B s)
  refine ⟨⟨[i',j'],[],fun _ y => a (y 0) (y 1),h⟩,fun g hg x y => ?_⟩
  unfold lattice
  rw [changed_pair,← act_two_nil d (fun i => (g i.val).mat true)
    (fun i => (g i.val).mat false) i' j' a x y]
  exact hg _ _

theorem test_inverse (i j : I) (e : Hom C j ≃ₗ[PadicAlgCl p] Dual (PadicAlgCl p) (Hom C i))
    (h : Ribbon.Finite hs N [] [C i,C j] (fun x _ => (N : PadicAlgCl p)^2 *
        (C j).B.repr (e.symm ((C i).B.coord (x 0))) (x 1))) :
    ByStages (tests hs N C) fun g => ∀ᶠ n in atTop, ∀ x y,
      (N : PadicAlgCl p)^2 * (lattice C (g n) j).repr
        (e.symm ((lattice C (g n) i).coord x)) y ∈ integers p := by
  classical
  apply ByStages.operation (fun g => ∀ x y, (N : PadicAlgCl p)^2 *
    (lattice C g j).repr (e.symm ((lattice C g i).coord x)) y ∈ integers p)
  refine ⟨{i,j},fun T hT => ?_⟩
  let i' : T := ⟨i,hT (by simp)⟩
  let j' : T := ⟨j,hT (by simp)⟩
  let d := fun i : T => dim C i.val
  let a := fun r s => (N : PadicAlgCl p)^2 * (C j).B.repr (e.symm ((C i).B.coord r)) s
  refine ⟨⟨[],[i',j'],fun x _ => a (x 0) (x 1),h⟩,fun g hg x y => ?_⟩
  unfold lattice
  rw [changed_inverse,← act_nil_two d (fun i => (g i.val).mat true)
    (fun i => (g i.val).mat false) i' j' a x y]
  exact hg _ _

end LeanK6.Exhaust
