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

public import LeanK6.TensorNorms.FiniteSubsets.Actions

/-! # The countable family of structural constants -/
@[expose] public section
noncomputable section
namespace LeanK6.Simple.Data
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.Ribbon LeanK6.Exhaust Module Matrix Filter
open LeanK6.IntegralTensors.Orbit
open scoped Kronecker
open LeanK6.Flag.TensorSlots

attribute [local implicit_reducible] Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

variable {p : ℕ} [Fact p.Prime] {H ι S : Type} [Ring H] [HopfAlgebra (PadicAlgCl p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (PadicAlgCl p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H))}
    [Fintype S] [DecidableEq S] (T : Data b hb hs S) (N : ℕ)


local notation "k" => PadicAlgCl p

structure Good (G : ℕ → T.Stage) : Prop where
  composition : T.composition G
  tensors : T.tensors G
  pairs : T.pairs G
  inverses : T.inverses N G
  ident : ∀ u : W S, T.supported G u u 1
  inc : ∀ (m : ℕ) (u : Fin m → W S) (i : Fin m), T.supported G (u i) (.sum u) (insertCell (fun i => T.X (u i)) i)
  proj : ∀ (m : ℕ) (u : Fin m → W S) (i : Fin m), T.supported G (.sum u) (u i) (removeCell (fun i => T.X (u i)) i)
  assoc : ∀ u v w : W S, T.supported G ((u.tensor v).tensor w) (u.tensor (v.tensor w)) (perm k (Equiv.prodAssoc (T.X u).V (T.X v).V (T.X w).V))
  assocInv : ∀ u v w : W S, T.supported G (u.tensor (v.tensor w)) ((u.tensor v).tensor w) (perm k (Equiv.prodAssoc (T.X u).V (T.X v).V (T.X w).V).symm)
  lunit : ∀ u : W S, T.supported G (.tensor .unit u) u (perm k (Equiv.punitProd (T.X u).V))
  lunitInv : ∀ u : W S, T.supported G u (.tensor .unit u) (perm k (Equiv.punitProd (T.X u).V).symm)
  runit : ∀ u : W S, T.supported G (u.tensor .unit) u (perm k (Equiv.prodPUnit (T.X u).V))
  runitInv : ∀ u : W S, T.supported G u (u.tensor .unit) (perm k (Equiv.prodPUnit (T.X u).V).symm)
  reverse : ∀ u v : W S, T.supported G (u.tensor v).dual (v.dual.tensor u.dual) (perm k (Equiv.prodComm (T.X u).V (T.X v).V))
  reverseInv : ∀ u v : W S, T.supported G (v.dual.tensor u.dual) (u.tensor v).dual (perm k (Equiv.prodComm (T.X u).V (T.X v).V).symm)
  dunit : T.supported G (.dual .unit) .unit (1 : Matrix Unit Unit k)
  dunitInv : T.supported G .unit (.dual .unit) (1 : Matrix Unit Unit k)
  pivot : ∀ u : W S, T.supported G u u.dual.dual (1 : Matrix (T.X u).V (T.X u).V k)
  pivotInv : ∀ u : W S, T.supported G u.dual.dual u (1 : Matrix (T.X u).V (T.X u).V k)
  braid : ∀ u v : W S, T.supported G (u.tensor v) (v.tensor u) (cross (T.X u).A (T.X v).R)
  unbraid : ∀ u v : W S, T.supported G (v.tensor u) (u.tensor v) (inverseCross (T.X u).A (T.X v).R (antipode (read b)))
  cup : ∀ u : W S, T.supported G .unit (u.dual.tensor u) (Duality.cup k (T.X u).V)
  cupLeft : ∀ u : W S, T.supported G .unit (u.tensor u.dual) (Duality.cup k (T.X u).V)
  capLeft : ∀ u : W S, T.supported G (u.dual.tensor u) .unit (Duality.cap k (T.X u).V)
  cap : ∀ u : W S, T.supported G (u.tensor u.dual) .unit (Duality.cap k (T.X u).V)

theorem ident_ok : ByStages (T.tasks N) (fun G => ∀ u : W S, T.supported G u u 1) := by
    apply ByStages.all
    intro u
    exact T.constant_ok N u u (.ident (T.frame u))

theorem inc_ok : ByStages (T.tasks N) (fun G => ∀ (m : ℕ) (u : Fin m → W S) (i : Fin m), T.supported G (u i) (.sum u) (insertCell (fun i => T.X (u i)) i)) := by
    apply ByStages.all
    intro m
    apply ByStages.all
    intro u
    apply ByStages.all
    intro i
    exact T.constant_ok N (u i) (.sum u) (.inc (fun j => T.frame (u j)) i)

theorem proj_ok : ByStages (T.tasks N) (fun G => ∀ (m : ℕ) (u : Fin m → W S) (i : Fin m), T.supported G (.sum u) (u i) (removeCell (fun i => T.X (u i)) i)) := by
    apply ByStages.all
    intro m
    apply ByStages.all
    intro u
    apply ByStages.all
    intro i
    exact T.constant_ok N (.sum u) (u i) (.proj (fun j => T.frame (u j)) i)

theorem assoc_ok : ByStages (T.tasks N) (fun G => ∀ u v w : W S, T.supported G ((u.tensor v).tensor w) (u.tensor (v.tensor w)) (perm k (Equiv.prodAssoc (T.X u).V (T.X v).V (T.X w).V))) := by
    apply ByStages.all
    intro u
    apply ByStages.all
    intro v
    apply ByStages.all
    intro w
    exact T.constant_ok N ((u.tensor v).tensor w) (u.tensor (v.tensor w)) (.assoc (T.frame u) (T.frame v) (T.frame w))

theorem assocInv_ok : ByStages (T.tasks N) (fun G => ∀ u v w : W S, T.supported G (u.tensor (v.tensor w)) ((u.tensor v).tensor w) (perm k (Equiv.prodAssoc (T.X u).V (T.X v).V (T.X w).V).symm)) := by
    apply ByStages.all
    intro u
    apply ByStages.all
    intro v
    apply ByStages.all
    intro w
    exact T.constant_ok N (u.tensor (v.tensor w)) ((u.tensor v).tensor w) (.assocInv (T.frame u) (T.frame v) (T.frame w))

theorem lunit_ok : ByStages (T.tasks N) (fun G => ∀ u : W S, T.supported G (.tensor .unit u) u (perm k (Equiv.punitProd (T.X u).V))) := by
    apply ByStages.all
    intro u
    exact T.constant_ok N (.tensor .unit u) u (.lunit (T.frame u))

theorem lunitInv_ok : ByStages (T.tasks N) (fun G => ∀ u : W S, T.supported G u (.tensor .unit u) (perm k (Equiv.punitProd (T.X u).V).symm)) := by
    apply ByStages.all
    intro u
    exact T.constant_ok N u (.tensor .unit u) (.lunitInv (T.frame u))

theorem runit_ok : ByStages (T.tasks N) (fun G => ∀ u : W S, T.supported G (u.tensor .unit) u (perm k (Equiv.prodPUnit (T.X u).V))) := by
    apply ByStages.all
    intro u
    exact T.constant_ok N (u.tensor .unit) u (.runit (T.frame u))

theorem runitInv_ok : ByStages (T.tasks N) (fun G => ∀ u : W S, T.supported G u (u.tensor .unit) (perm k (Equiv.prodPUnit (T.X u).V).symm)) := by
    apply ByStages.all
    intro u
    exact T.constant_ok N u (u.tensor .unit) (.runitInv (T.frame u))

theorem reverse_ok : ByStages (T.tasks N) (fun G => ∀ u v : W S, T.supported G (u.tensor v).dual (v.dual.tensor u.dual) (perm k (Equiv.prodComm (T.X u).V (T.X v).V))) := by
    apply ByStages.all
    intro u
    apply ByStages.all
    intro v
    exact T.constant_ok N (u.tensor v).dual (v.dual.tensor u.dual) (.reverse (T.frame u) (T.frame v))

theorem reverseInv_ok : ByStages (T.tasks N) (fun G => ∀ u v : W S, T.supported G (v.dual.tensor u.dual) (u.tensor v).dual (perm k (Equiv.prodComm (T.X u).V (T.X v).V).symm)) := by
    apply ByStages.all
    intro u
    apply ByStages.all
    intro v
    exact T.constant_ok N (v.dual.tensor u.dual) (u.tensor v).dual (.reverseInv (T.frame u) (T.frame v))

theorem dunit_ok : ByStages (T.tasks N) (fun G => T.supported G (.dual .unit) .unit (1 : Matrix Unit Unit k)) := by
    exact T.constant_ok N (.dual .unit) .unit .dunit

theorem dunitInv_ok : ByStages (T.tasks N) (fun G => T.supported G .unit (.dual .unit) (1 : Matrix Unit Unit k)) := by
    exact T.constant_ok N .unit (.dual .unit) .dunitInv

theorem pivot_ok : ByStages (T.tasks N) (fun G => ∀ u : W S, T.supported G u u.dual.dual (1 : Matrix (T.X u).V (T.X u).V k)) := by
    apply ByStages.all
    intro u
    exact T.constant_ok N u u.dual.dual (.pivot (T.frame u))

theorem pivotInv_ok : ByStages (T.tasks N) (fun G => ∀ u : W S, T.supported G u.dual.dual u (1 : Matrix (T.X u).V (T.X u).V k)) := by
    apply ByStages.all
    intro u
    exact T.constant_ok N u.dual.dual u (.pivotInv (T.frame u))

theorem braid_ok : ByStages (T.tasks N) (fun G => ∀ u v : W S, T.supported G (u.tensor v) (v.tensor u) (cross (T.X u).A (T.X v).R)) := by
    apply ByStages.all
    intro u
    apply ByStages.all
    intro v
    exact T.constant_ok N (u.tensor v) (v.tensor u) (.braid (T.frame u) (T.frame v))

theorem unbraid_ok : ByStages (T.tasks N) (fun G => ∀ u v : W S, T.supported G (v.tensor u) (u.tensor v) (inverseCross (T.X u).A (T.X v).R (antipode (read b)))) := by
    apply ByStages.all
    intro u
    apply ByStages.all
    intro v
    exact T.constant_ok N (v.tensor u) (u.tensor v) (.unbraid (T.frame u) (T.frame v))

theorem cup_ok : ByStages (T.tasks N) (fun G => ∀ u : W S, T.supported G .unit (u.dual.tensor u) (Duality.cup k (T.X u).V)) := by
    apply ByStages.all
    intro u
    exact T.constant_ok N .unit (u.dual.tensor u) (.cup (T.frame u))

theorem cupLeft_ok : ByStages (T.tasks N) (fun G => ∀ u : W S, T.supported G .unit (u.tensor u.dual) (Duality.cup k (T.X u).V)) := by
    apply ByStages.all
    intro u
    exact T.constant_ok N .unit (u.tensor u.dual) (.cupLeft (T.frame u))

theorem capLeft_ok : ByStages (T.tasks N) (fun G => ∀ u : W S, T.supported G (u.dual.tensor u) .unit (Duality.cap k (T.X u).V)) := by
    apply ByStages.all
    intro u
    exact T.constant_ok N (u.dual.tensor u) .unit (.capLeft (T.frame u))

theorem cap_ok : ByStages (T.tasks N) (fun G => ∀ u : W S, T.supported G (u.tensor u.dual) .unit (Duality.cap k (T.X u).V)) := by
    apply ByStages.all
    intro u
    exact T.constant_ok N (u.tensor u.dual) .unit (.cap (T.frame u))

theorem good_byStages : ByStages (T.tasks N) (T.Good N) := by
  have h := T.cap_ok N
  have h := (T.capLeft_ok N).both h
  have h := (T.cupLeft_ok N).both h
  have h := (T.cup_ok N).both h
  have h := (T.unbraid_ok N).both h
  have h := (T.braid_ok N).both h
  have h := (T.pivotInv_ok N).both h
  have h := (T.pivot_ok N).both h
  have h := (T.dunitInv_ok N).both h
  have h := (T.dunit_ok N).both h
  have h := (T.reverseInv_ok N).both h
  have h := (T.reverse_ok N).both h
  have h := (T.runitInv_ok N).both h
  have h := (T.runit_ok N).both h
  have h := (T.lunitInv_ok N).both h
  have h := (T.lunit_ok N).both h
  have h := (T.assocInv_ok N).both h
  have h := (T.assoc_ok N).both h
  have h := (T.proj_ok N).both h
  have h := (T.inc_ok N).both h
  have h := (T.ident_ok N).both h
  have h := (T.inverse_ok N).both h
  have h := (T.pair_ok N).both h
  have h := (T.tensor_ok N).both h
  have h := (T.composition_ok N).both h
  refine h.imp fun G hG => ?_
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩ := hG
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩

/-- Each fixed operation has integral coefficients for all sufficiently
large stages. The cutoff may depend on that operation. -/
theorem finite_stages (h : AllContractions (b := b) (hb := hb) hs N) :
    ∃ G, T.Good N G := sequence h (T.good_byStages N)

end LeanK6.Simple.Data
