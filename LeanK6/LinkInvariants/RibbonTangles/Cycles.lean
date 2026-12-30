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

public import LeanK6.LinkInvariants.RibbonTangles.Connected

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Cyclic copies of the port lists (§5.2)
-/

noncomputable section
namespace LeanK6.Ribbon
open LeanK6.IntegralTensors LeanK6.IntegralTensors.Orbit


variable {I : Type*} {K : Type*} {V E : Type} [DecidableEq E]
    {d : I → ℕ} {c : E → I} {G : Wiring V E}
    {D : Diag K d} {A : Entries V (Index d c) K}
    {N : ℕ} {Allowed : K → Prop}

open Wiring

private theorem advance_retreat {n : ℕ} (i : Fin (n+1)) :
    advance (retreat i) = i := by
  induction i using Fin.cases with
  | zero => simp [retreat]
  | succ i => simp [retreat]

private theorem retreat_eq {n : ℕ} (i j : Fin (n+1)) :
    retreat j = i ↔ advance i = j := by
  constructor
  · intro h; rw [← h,advance_retreat]
  · intro h; rw [← h,retreat_advance]

/-- Output ports stay on their own sheets. The input of the marked edge
on sheet i is read at the output on the next sheet. -/
theorem Network.cycle (h : Network G D c A) (a : E) (n : ℕ) :
    Network (G.cycle a n) D (fun z => c z.2) (copies A a n) := by
  rintro ⟨i,w⟩
  obtain ⟨u,v,hu,hv,ha⟩ := h w
  let f (e : E) := (if e = a then advance i else i,e)
  let g (e : E) := (i,e)
  refine ⟨u.map f,v.map g,⟨hu.nodup.map (fun _ _ he => congrArg Prod.snd he),?_⟩,
    ⟨hv.nodup.map (fun _ _ he => congrArg Prod.snd he),?_⟩,?_⟩
  · intro z
    rw [List.mem_map]
    constructor
    · rintro ⟨e,he,rfl⟩
      have hw := Finset.mem_singleton.mp ((hu.mem _).mp he).1
      by_cases h : e = a
      · subst e
        simp [Wiring.cycle,f,hw]
      · simp [Wiring.cycle,f,h,hw]
    · rcases z with ⟨j,e⟩
      intro h
      have ht := Finset.mem_singleton.mp h.1
      have hd := congrArg Prod.snd ht
      have hs := congrArg Prod.fst ht
      refine ⟨e,(hu.mem _).mpr ⟨Finset.mem_singleton.mpr hd,by simp⟩,Prod.ext ?_ rfl⟩
      by_cases he : e = a
      · simp only [Wiring.cycle,ite_eq_left he] at hs
        simpa only [f,ite_eq_left he] using (retreat_eq i j).mp hs
      · simp only [Wiring.cycle,ite_eq_right he] at hs
        simpa only [f,ite_eq_right he] using hs.symm
  · intro z
    rw [List.mem_map]
    constructor
    · rintro ⟨e,he,rfl⟩
      have hw := Finset.mem_singleton.mp ((hv.mem _).mp he).1
      simp [Wiring.cycle,g,hw]
    · rcases z with ⟨j,e⟩
      intro h
      have ht := Finset.mem_singleton.mp h.1
      exact ⟨e,(hv.mem _).mpr ⟨Finset.mem_singleton.mpr (congrArg Prod.snd ht),by simp⟩,
        Prod.ext (congrArg Prod.fst ht).symm rfl⟩
  · exact ha.relabel (c' := fun z : Fin (n+1) × E => c z.2) f g
      (fun x e => x (f e)) (fun x e => x (g e))
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

variable [Field K] [Fintype E] [Fintype V]

omit [Fintype V] in
theorem weighted_copies (N : ℕ) (G : Wiring V E) (A : Entries V (Index d c) K)
    (a : E) (n : ℕ) :
    copies (weighted N G A) a n =
      weighted (c := fun z : Fin (n+1) × E => c z.2) N (G.cycle a n) (copies A a n) := by
  funext z x y
  obtain ⟨i,w⟩ := z
  simp only [IntegralTensors.copies,weighted,Wiring.cycle_outputs]

theorem Network.expands [Nonempty V] (h : Network G D c A) (κ : Calculus D N Allowed)
    (hc : G.Connected) :
    Expands Allowed N G (weighted N G A) where
  local_entries w x x' y y' hx hy := by
    simp only [weighted,h.uses w x x' y y' hx hy]
  original := h.expansion κ hc
  rewired a n hg _ := by
    rw [weighted_copies]
    exact (h.cycle a n).expansion κ hg

end LeanK6.Ribbon
