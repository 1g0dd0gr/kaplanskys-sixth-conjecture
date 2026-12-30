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

public import LeanK6.InvariantTensors.TensorLattice.Words.Lattices
public import LeanK6.TensorNorms.CompatibleBases.Shift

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


open TensorLattice (mem_lattice)
local notation "O" => integers p

variable (N : ℕ)

theorem simple_injective : Function.Injective T.L := by
  intro i j h
  by_contra h'
  have e : Iso (T.L i) (T.L j) := by rw [h]; exact Iso.refl _
  have he := e.gf
  rw [T.family.off i j h' _ e.hf,Matrix.mul_zero] at he
  have := T.family.pos i
  exact zero_ne_one he

def label : Letter.{0} t (read b) → S :=
  have : Nonempty S := ⟨T.e⟩
  Function.invFun T.L

theorem label_L (a : S) : label T (T.L a) = a :=
  have : Nonempty S := ⟨T.e⟩
  Function.leftInverse_invFun (simple_injective T) a

abbrev Scale (S : Type) (p : ℕ) [Fact p.Prime] := S → ℕ → (PadicAlgCl p)ˣ

variable (z : Scale S p) (n : ℕ)

def formCharge : ∀ {U}, Form b hb U → kˣ
  | _, .atom U => z (label T U) n
  | _, .unit | _, .sum _ | _, .box _ _ _ => 1
  | _, .tensor u v => formCharge u * formCharge v
  | _, .dual _ u => (formCharge u)⁻¹

def singleForm : ∀ {U}, Form b hb U → Prop
  | _, .sum _ => False
  | _, _ => True

theorem formCharge_frame (w : W S) :
    formCharge T z n (T.frame w) = Data.charge z n w := by
  induction w with
  | atom a => exact congrArg (fun a => z a n) (label_L T a)
  | unit => rfl
  | tensor u v h g => exact congrArg₂ (· * ·) h g
  | dual u h => exact congrArg Inv.inv h
  | sum u h => rfl

theorem single_frame (w : Plain S) : singleForm (T.frame w.val) := by
  obtain ⟨w,hw⟩ := w
  cases w <;> trivial

theorem formCharge_free {U V} {u : Form b hb U} {v : Form b hb V} {a : Matrix V.V U.V k}
    (h : Free hs u v a) (hu : singleForm u) (hv : singleForm v) :
    formCharge T z n u = formCharge T z n v := by
  cases h <;> simp [singleForm,formCharge,mul_assoc,mul_comm] at *

theorem charge_free (u v : Plain S) {a : Matrix (T.X v.val).V (T.X u.val).V k}
    (h : Free hs (T.frame u.val) (T.frame v.val) a) :
    Data.charge z n u.val = Data.charge z n v.val := by
  rw [← formCharge_frame T,← formCharge_frame T]
  exact formCharge_free T z n h (single_frame T u) (single_frame T v)

def dilate (u v : W S) : k := ↑(Data.charge z n u / Data.charge z n v)

def rescale (g : Stage T) : Stage T := fun i =>
  changeOf ((T.standard i.1.val i.2.val).equivFun.symm.trans
    (((basis T g i.1 i.2).unitsSMul fun _ =>
      Data.charge z n i.2.val / Data.charge z n i.1.val).equivFun))

theorem repr_rescale (g : Stage T) (u v : Plain S) (a : T.hom u.val v.val)
    (i : T.Idx u.val v.val) :
    (basis T (rescale T z n g) u v).repr a i =
      (basis T g u v).repr (dilate z n u.val v.val • a) i := by
  let A := (basis T g u v).unitsSMul fun _ => Data.charge z n v.val / Data.charge z n u.val
  refine (repr_changeOf (T.standard u.val v.val) A a i).trans ?_
  unfold A
  rw [Basis.repr_unitsSMul,inv_div,Units.smul_def]
  exact (congrArg (fun f => f i) ((basis T g u v).repr.map_smul (dilate z n u.val v.val) a)).symm

theorem mem_rescale (g : Stage T) (u v : Plain S) (a : T.hom u.val v.val) :
    a ∈ small T (rescale T z n g) u v ↔ dilate z n u.val v.val • a ∈ small T g u v := by
  simp only [small,mem_lattice,repr_rescale]

omit [Fintype S] in
theorem dilate_comp (u v w : W S) :
    dilate z n u w = dilate z n v w * dilate z n u v := by
  unfold dilate
  rw [← Units.val_mul,mul_comm,div_mul_div_cancel]

omit [Fintype S] in
theorem dilate_tensor (u v w y : W S) :
    dilate z n (u.tensor w) (v.tensor y) = dilate z n u v * dilate z n w y := by
  unfold dilate
  rw [← Units.val_mul,div_mul_div_comm,Data.charge,Data.charge]

omit [Fintype S] in
theorem dilate_inverse (u v : W S) : dilate z n u v * dilate z n v u = 1 := by
  rw [← dilate_comp]
  simp [dilate]

theorem dilate_trace {u v : W S} (a : T.hom u v) (c : T.hom v u) :
    trace ((dilate z n v u • c).val * (dilate z n u v • a).val) = trace (c.val * a.val) := by
  change trace ((dilate z n v u • c.val) * (dilate z n u v • a.val)) = _
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,dilate_inverse,one_smul]

def rescaled (G : ℕ → Stage T) : ℕ → Stage T := fun n => rescale T z n (G n)

def Robust (P : (ℕ → Stage T) → Prop) : Prop :=
  ByStages (tasks T N) fun G => ∀ z, P (rescaled T z G)

namespace Robust
variable {T N} {P Q : (ℕ → Stage T) → Prop}

theorem imp (h : Robust T N P) (f : ∀ G, P G → Q G) : Robust T N Q :=
  ByStages.imp h fun _ hG c => f _ (hG c)

theorem both (h : Robust T N P) (h' : Robust T N Q) : Robust T N fun G => P G ∧ Q G :=
  ByStages.imp (ByStages.both h h') fun _ hd c => ⟨hd.1 c,hd.2 c⟩

theorem all {A : Type} [Countable A] {R : (ℕ → Stage T) → A → Prop}
    (h : ∀ a, Robust T N (fun G => R G a)) : Robust T N fun G => ∀ a, R G a :=
  ByStages.imp (ByStages.all (U := fun G i => ∀ c, R (rescaled T c G) i) h)
    fun _ hh c i => hh i c

end Robust

end LeanK6.Divisibility.SimpleWords
