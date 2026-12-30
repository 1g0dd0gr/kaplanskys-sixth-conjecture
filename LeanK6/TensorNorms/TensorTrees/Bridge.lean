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

public import LeanK6.TensorNorms.TensorTrees.Tags
public import LeanK6.TensorNorms.TensorTrees.Block
public import LeanK6.TensorNorms.TensorTrees.Components
public import LeanK6.TensorNorms.CompatibleBases.Lattice

/-! # Corresponding words and morphisms over the two fields -/
@[expose] public section
noncomputable section
namespace LeanK6.Tree
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Module Matrix
open LeanK6.Simple LeanK6.Exhaust LeanK6.Structure LeanK6.Rigidity LeanK6.Ultra LeanK6.Tower
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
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

/-- Convergence is imposed only on the finite tuple of structural
constants. The convergence of every fixed tree calculation follows. -/
structure Bridge where
  stage : ℕ → Setup hb hs L D F
  limit : Setup hc hs' L' D F
  x : ℕ → D.Entry F → k
  y : D.Entry F → K
  finite : ∀ n, (stage n).Displays (x n)
  infinite : limit.Displays y
  converges : ∀ i, Lim (fun n => x n i) (y i)

namespace Bridge
variable {hb hc hs hs' L L' D F} (R : Bridge hb hc hs hs' L L' D F)
local notation "X" => W.obj hs L hb
local notation "Y" => W.obj hs' L' hc

abbrev start (n : ℕ) := (R.stage n).atWord
abbrev finish := R.limit.atWord

def Match (u v : W S) (f : ℕ → Matrix (X v).V (X u).V k) (g : Matrix (Y v).V (Y u).V K) : Prop :=
  ∀ a i j, Block (fun n => (R.start n u).part (R.start n v) (f n) a i j)
    ((R.finish u).part (R.finish v) g a i j)

structure Rel (u v : W S) (f : ℕ → Matrix (X v).V (X u).V k) (g : Matrix (Y v).V (Y u).V K) :
    Prop where
  mem : ∀ n, f n ∈ Maps (X u) (X v)
  mem' : g ∈ Maps (Y u) (Y v)
  parts : R.Match u v f g

abbrev Correspond (u v : W S) (f : ℕ → Maps (X u) (X v)) (g : Maps (Y u) (Y v)) :=
  VectorLimit (fun n => (R.stage n).basis u v) (R.limit.basis u v) f g

variable {R} {u v w : W S}

theorem of_coordinates {f : ℕ → Maps (X u) (X v)} {g : Maps (Y u) (Y v)}
    (h : R.Correspond u v f g) : R.Rel u v (fun n => (f n).val) g.val := by
  refine ⟨fun n => (f n).property,g.property,fun a i j => ?_⟩
  exact Block.of_eq (h ⟨a,i,j⟩) (fun n => (R.start n u).part_scalar _ (R.stage n).family (f n) a i j)
    ((R.finish u).part_scalar _ R.limit.family g a i j)

theorem to_coordinates {f : ℕ → Maps (X u) (X v)} {g : Maps (Y u) (Y v)}
    (h : R.Match u v (fun n => (f n).val) g.val) : R.Correspond u v f g := by
  rintro ⟨a,i,j⟩
  have h' := (h a i j).coeff (Decomp.point (R.stage 0).family a) (Decomp.point R.limit.family a)
  have he (n : ℕ) := (R.start n u).part_scalar (R.start n v) (R.stage n).family (f n) a i j
  have he' := (R.finish u).part_scalar (R.finish v) R.limit.family g a i j
  simpa only [he,he',Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] using h'

theorem Rel.congr {f f' : ℕ → Matrix (X v).V (X u).V k} {g g' : Matrix (Y v).V (Y u).V K}
    (h : R.Rel u v f g) (he : ∀ n, f n = f' n) (he' : g = g') : R.Rel u v f' g' := by
  rwa [← funext he,← he']

theorem ident (R : Bridge hb hc hs hs' L L' D F) (u : W S) : R.Rel u u (fun _ => 1) 1 :=
  ⟨fun _ => Maps.ident _, Maps.ident _, fun a i j => Block.delta (i = j)
    (fun n => (R.start n u).part_id a i j) ((R.finish u).part_id a i j)⟩

theorem Rel.comp {f : ℕ → Matrix (X v).V (X u).V k} {f' : ℕ → Matrix (X w).V (X v).V k}
    {g : Matrix (Y v).V (Y u).V K} {g' : Matrix (Y w).V (Y v).V K}
    (h' : R.Rel v w f' g') (h : R.Rel u v f g) :
    R.Rel u w (fun n => f' n * f n) (g' * g) := by
  refine ⟨fun n => Maps.comp (h'.mem n) (h.mem n),Maps.comp h'.mem' h.mem',fun a i j => ?_⟩
  have hm := Block.sum (fun l => (h'.parts a i l).mul (h.parts a l j))
  exact hm.congr (fun n => ((R.start n u).part_mul (R.start n v) (R.start n w)
    (R.stage n).family (g := f' n) (h.mem n) a i j).symm)
    ((R.finish u).part_mul (R.finish v) (R.finish w) R.limit.family (g := g') h.mem' a i j).symm

end Bridge
end LeanK6.Tree
