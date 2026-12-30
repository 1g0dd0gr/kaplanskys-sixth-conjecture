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

public import LeanK6.InvariantTensors.TensorLattice.Words.Charges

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

def Eventually (P : Stage T → Prop) : Prop :=
  Robust T N fun G => ∀ᶠ n in atTop, P (G n)

namespace Eventually
variable {T N} {P Q : Stage T → Prop}

theorem always (h : ∀ g, P g) : Eventually T N P :=
  ⟨∅,Set.countable_empty,Set.empty_subset _,fun _ _ _ => Filter.Eventually.of_forall fun _ => h _⟩

theorem imp (h : Eventually T N P) (f : ∀ g, P g → Q g) : Eventually T N Q :=
  Robust.imp h fun _ he => he.mono fun _ hv => f _ hv

theorem all {A : Type} [Fintype A] {R : A → Stage T → Prop}
    (h : ∀ a, Eventually T N (R a)) : Eventually T N fun g => ∀ a, R a g :=
  Robust.imp (Robust.all (R := fun G a => ∀ᶠ n in atTop, R a (G n)) h)
    fun _ hh => Filter.eventually_all.mpr hh

end Eventually

theorem comp_test (u v w : Plain S) :
    Eventually T N fun g =>
      ∀ a ∈ small T g v w, ∀ c ∈ small T g u v,
        compose (T.X u.val) (T.X v.val) (T.X w.val) a c ∈ small T g u w := by
  have h := test_binary (colors T) (v,w) (u,v) (u,w)
    (compose (T.X u.val) (T.X v.val) (T.X w.val))
    (Ribbon.Finite.comp (hs := hs) (N := N) (T.frame u.val) (T.frame v.val) (T.frame w.val)
      (T.standard v.val w.val) (T.standard u.val v.val) (T.standard u.val w.val))
  refine h.imp fun G hG z => hG.mono fun n hn a ha c hc => ?_
  unfold rescaled at ha hc ⊢
  rw [mem_rescale,dilate_comp z n u.val v.val w.val,← smul_smul,smul_comm]
  have h' := bilinear (basis T (G n) v w) (basis T (G n) u v) (basis T (G n) u w)
    (compose (T.X u.val) (T.X v.val) (T.X w.val)) hn _
    ((mem_rescale _ _ _ _ _ _ _).mp ha) _ ((mem_rescale _ _ _ _ _ _ _).mp hc)
  simpa only [small,map_smul,LinearMap.smul_apply] using! h'

theorem tensor_test (u v w z : Plain S) :
    Eventually T N fun g =>
      ∀ a ∈ small T g u v, ∀ c ∈ small T g w z,
        tensorMap hb (T.X u.val) (T.X v.val) (T.X w.val) (T.X z.val) a c ∈
          small T g (times u w) (times v z) := by
  have h := test_binary (colors T) (u,v) (w,z) (times u w,times v z)
    (tensorMap hb (T.X u.val) (T.X v.val) (T.X w.val) (T.X z.val))
    (Ribbon.Finite.tensor (hs := hs) (N := N) (T.frame u.val) (T.frame v.val)
      (T.frame w.val) (T.frame z.val) (T.standard u.val v.val) (T.standard w.val z.val)
      (T.standard (u.val.tensor w.val) (v.val.tensor z.val)))
  refine h.imp fun G hG y => hG.mono fun n hn a ha c hc => ?_
  unfold rescaled at ha hc ⊢
  rw [mem_rescale]
  change dilate y n (u.val.tensor w.val) (v.val.tensor z.val) • _ ∈ _
  rw [dilate_tensor,← smul_smul,smul_comm]
  have h' := bilinear (basis T (G n) u v) (basis T (G n) w z) (basis T (G n) (times u w) (times v z))
    (tensorMap hb (T.X u.val) (T.X v.val) (T.X w.val) (T.X z.val)) hn _
    ((mem_rescale _ _ _ _ _ _ _).mp ha) _ ((mem_rescale _ _ _ _ _ _ _).mp hc)
  simpa only [small,map_smul,LinearMap.smul_apply] using! h'

theorem pair_test (u v : Plain S) :
    Eventually T N fun g =>
      ∀ a ∈ small T g u v, ∀ c ∈ small T g v u, trace (c.val * a.val) ∈ O := by
  have h := test_pair (colors T) (u,v) (v,u) (pairing (T.X u.val) (T.X v.val)).flip
    (Ribbon.Finite.pair (hs := hs) (N := N) (T.frame u.val) (T.frame v.val)
      (T.standard u.val v.val) (T.standard v.val u.val))
  refine h.imp fun G hG z => hG.mono fun n hn a ha c hc => ?_
  unfold rescaled at ha hc
  rw [← dilate_trace T z n]
  exact pairing_mem (basis T (G n) u v) (basis T (G n) v u)
      (pairing (T.X u.val) (T.X v.val)).flip hn _
    ((mem_rescale _ _ _ _ _ _ _).mp ha) _ ((mem_rescale _ _ _ _ _ _ _).mp hc)

theorem inverse_test [DecidableEq S] (u v : Plain S) :
    Eventually T N fun g =>
      ∀ c : T.hom v.val u.val, (∀ a ∈ small T g u v, trace (c.val * a.val) ∈ O) →
        (N : k)^2 • c ∈ small T g v u := by
  have h := test_inverse (colors T) (u,v) (v,u) (T.traceIso u.val v.val)
    (Ribbon.Finite.inverse (hs := hs) (N := N) (T.frame u.val) (T.frame v.val)
      (T.standard u.val v.val) (T.standard v.val u.val) (T.traceIso u.val v.val)
      (T.traceIso_apply u.val v.val))
  refine h.imp fun G hG z => hG.mono fun n hn c hc => ?_
  unfold rescaled at hc ⊢
  rw [mem_rescale,smul_comm]
  refine inverse_mem (basis T (G n) u v) (basis T (G n) v u) (T.traceIso u.val v.val) ((N : k)^2) hn _ ?_
  intro a ha
  have he := hc (dilate z n v.val u.val • a) (by
    rw [mem_rescale,smul_smul,dilate_inverse,one_smul]
    exact ha)
  change trace ((dilate z n v.val u.val • c.val) * a.val) ∈ _
  change trace (c.val * (dilate z n v.val u.val • a.val)) ∈ _ at he
  rwa [Matrix.smul_mul,← Matrix.mul_smul]

theorem constant_test (u v : Plain S) (a : T.hom u.val v.val)
    (h : a.val = 0 ∨ Free hs (T.frame u.val) (T.frame v.val) a.val) :
    Eventually T N fun g => a ∈ small T g u v := by
  rcases h with h|h
  · have eq : a = 0 := Subtype.ext h
    exact Eventually.always fun _ => eq.symm ▸ zero_mem _
  have h' := test_constant (colors T) (u,v) a
    (Ribbon.Finite.constant (hs := hs) (N := N) (T.frame u.val) (T.frame v.val)
      a.val a.property h (T.standard u.val v.val))
  refine h'.imp fun G hG z => hG.mono fun n hn => ?_
  change a ∈ small T (rescale T z n (G n)) u v
  rw [mem_rescale,dilate,charge_free T z n u v h,div_self',Units.val_one,one_smul]
  exact (mem_lattice O (basis T (G n) u v) _).mpr hn

end LeanK6.Divisibility.SimpleWords
