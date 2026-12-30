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

public import LeanK6.Moduli.UniversalCurve.Representability.Extension

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter

variable {m : ℕ} {R S : Type} [CommRing R] [CommRing S]
variable {i j k a b : Fin m} {u v w : R}

namespace Data
variable {d e : Data m R}

def erase (q : Data (m+1) R) : Data m R where
  num i k j := q.num i.succ k.succ j.succ
  den i k j := q.den i.succ k.succ j.succ
  coprime _ _ _ := q.coprime _ _ _
  diag _ _ := q.diag _ _
  zero _ _ := q.zero _ _
  one h := q.one (Fin.succ_injective _ |>.ne h)
  reciprocal h g := q.reciprocal (Fin.succ_injective _ |>.ne h) (Fin.succ_injective _ |>.ne g)
  flip h _ := q.flip (Fin.succ_injective _ |>.ne h) _
  chain h g _ := q.chain (Fin.succ_injective _ |>.ne h) (Fin.succ_injective _ |>.ne g) _

def extra (q : Data (m+1) R) : Moving q.erase where
  num i j := q.num i.succ 0 j.succ
  den i j := q.den i.succ 0 j.succ
  coprime _ := q.coprime _ _ _
  swap h := q.flip (Fin.succ_injective _ |>.ne h) _
  incidence h g := q.chain (Fin.succ_injective _ |>.ne h) (Fin.succ_injective _ |>.ne g) _

theorem erase_push (q : Data (m+1) R) (f : R →+* S) : (q.push f).erase = q.erase.push f := rfl

theorem erase_augment (p : Moving d) : p.augment.erase = d := rfl

def Agree (d e : Data m R) (i k j : Fin m) : Prop :=
  d.num i k j * e.den i k j = e.num i k j * d.den i k j

theorem Agree.flip (h : d.Agree e i k j) (ne : i ≠ j) : d.Agree e j k i := by
  obtain ⟨x,u,v⟩ := proportional (d.coprime _ _ _) (e.coprime _ _ _) h
  have hc : IsCoprime (d.den i k j - d.num i k j) (d.den i k j) := by
    obtain ⟨s,t,c⟩ := d.coprime i k j
    exact ⟨-s,s+t,by linear_combination c⟩
  obtain ⟨w,a,b⟩ := proportional hc (d.coprime _ _ _) (d.flip ne k)
  have l := e.flip ne k
  rw [u,v] at l
  rw [Agree,a,b]
  apply x.isUnit.mul_right_inj.mp
  linear_combination w.val * l

theorem Agree.reciprocal (h : d.Agree e i k j) (ne : i ≠ j) (g : i ≠ k) :
    d.Agree e i j k := by
  obtain ⟨x,u,v⟩ := proportional (d.coprime _ _ _) (e.coprime _ _ _) h
  obtain ⟨w,a,b⟩ := proportional (d.coprime i k j).symm (d.coprime i j k)
    ((d.reciprocal ne g).symm.trans (mul_comm _ _))
  have l := e.reciprocal ne g
  rw [u,v] at l
  rw [Agree,a,b]
  apply x.isUnit.mul_right_inj.mp
  linear_combination -w.val * l

namespace Moving
variable {p : Moving d} {q : Moving e}

def Match (p : Moving d) (q : Moving e) : Prop :=
  ∀ ⦃i j⦄, i ≠ j → p.num i j * q.den i j = q.num i j * p.den i j

theorem Match.symm (h : Match p q) : Match q p := fun _ _ l => (h l).symm

theorem Match.trans {a : Data m R} {z : Moving a} (h : p.Match q) (k : q.Match z) :
    p.Match z := by
  intro i j g
  obtain ⟨u,v,w⟩ := proportional (q.coprime g) (z.coprime g) (k g)
  rw [v,w,← mul_assoc,mul_comm _ u.val,mul_assoc,h g,mul_assoc]

theorem Match.push (h : p.Match q) (f : R →+* S) : (p.push f).Match (q.push f) := by
  intro i j g
  simp only [Moving.push,← map_mul,h g]

theorem extra_match (p : Moving d) : p.augment.extra.Match p := by
  intro i j g
  change p.augment.num i.succ 0 j.succ * p.den i j = p.num i j * p.augment.den i.succ 0 j.succ
  rw [p.fresh_num g,p.fresh_den g]

def rebase (p : Moving d) (h : d.Rel e) : Moving e where
  num := p.num
  den := p.den
  coprime := p.coprime
  swap := p.swap
  incidence {i j a} g l := by
    obtain ⟨u,v,w⟩ := h.scale i a j
    rw [v,w]
    linear_combination u.val * p.incidence g l

theorem rebase_match (p : Moving d) (h : d.Rel e) : (p.rebase h).Match p :=
  fun _ _ _ => rfl

end Moving

theorem rel_iff (x y : Data (m+1) R) :
    x.Rel y ↔ x.erase.Rel y.erase ∧ x.extra.Match y.extra := by
  constructor
  · intro h
    exact ⟨fun i k j => h i.succ k.succ j.succ,fun i j _ => h i.succ 0 j.succ⟩
  rintro ⟨h,g⟩ i k j
  change x.Agree y i k j
  by_cases a : i = j
  · subst j; rw [Agree,x.diag,y.diag,zero_mul,zero_mul]
  by_cases b : i = k
  · subst k; rw [Agree,x.zero,y.zero,zero_mul,zero_mul]
  by_cases c : k = j
  · subst k; rw [Agree,x.one a,y.one a,mul_comm]
  cases i using Fin.cases <;> cases k using Fin.cases <;> cases j using Fin.cases <;>
    simp only [not_true_eq_false,Fin.succ_inj] at *
  · rename_i k j
    exact (Agree.reciprocal (d:=x) (e:=y) (i:=j.succ) (k:=0) (j:=k.succ)
      (g (Ne.symm c)) ((Fin.succ_injective _).ne (Ne.symm c)) (Ne.symm a)).flip (Ne.symm a)
  · exact g a
  · rename_i i k
    exact (Agree.reciprocal (d:=x) (e:=y) (i:=i.succ) (k:=0) (j:=k.succ)
      (g b) ((Fin.succ_injective _).ne b) a)
  · exact h _ _ _

end Data

end LeanK6.Divisibility.RootAlgebra.Ratios
end
