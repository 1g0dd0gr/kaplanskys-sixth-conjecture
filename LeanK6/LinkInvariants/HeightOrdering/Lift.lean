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
public import LeanK6.LinkInvariants.HeightOrdering.Picture

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.Layering

open LeanK6.Divisibility.Braiding LeanK6.Statements.Links CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5500

variable {C : Type}

open LinkPosition (Move Event Primitive Runs Twisted Realizes row block label surround adjusted)

variable {V : Type*} {σ : Equiv.Perm V} {x y z : V → ℝ} {color : V → C} {k depth : V → ℤ}
  {es fs : List (Event V)} {s t : List V} {log : List (V × Bool)}

theorem Captures.restrict_step (P : Mask) (e : Event V) {p}
    (hp : Primitive σ y color e.move p) (hm : Respects depth e.move)
    (D : Diagram (blockPort (label σ y color) depth e.move.src)
      (blockPort (label σ y color) depth e.move.tgt))
    (hD : ShowsAction (selected depth P e.move) (D.eval P)
      (translate (adjusted (label σ y color) k e.move p)))
    {b : Row C} {q : (port σ y color depth e.tgt).view P ⟶ b}
    (hq : Captures σ y color k (restrictEvents depth P es)
      (restrict depth P e.tgt) (restrict depth P t) q) :
    Captures σ y color k (restrictEvents depth P (e :: es))
      (restrict depth P e.src) (restrict depth P t)
      ((Diagram.around (label σ y color) depth e D).eval P ≫ q) := by
  rw [restrictEvents_cons]
  cases h : selected depth P e.move with
  | true =>
    obtain ⟨hs,ht⟩ := cut_selected depth P e h
    rw [ht] at hq
    rw [hs, ite_eq_left rfl]
    exact Captures.step (cut depth P e) hp
      (Diagram.eval_cut (label σ y color) depth P e (hD.on h)) hq
  | false =>
    have hs := cut_unselected depth P e hm h
    have he := Diagram.eval_erased (label σ y color) depth P e (hD.off h)
    rw [hs] at he
    rw [hs, ite_eq_right (by decide)]
    exact hq.transfer ((he.trans (.id (rowPort_view _ _ _ _).symm)).id_comp (.refl _))

theorem Picture.layered {p} (h : Picture σ y color k es s t p)
    (hd : ∀ e ∈ es, Respects depth e.move) :
    ∃ D : Diagram (port σ y color depth s) (port σ y color depth t),
      Matches D.full (translate p) ∧
      ∀ P, Captures σ y color k (restrictEvents depth P es)
        (restrict depth P s) (restrict depth P t) (D.eval P) := by
  induction h with
  | wires s =>
    refine ⟨.wires _, ?_, ?_⟩
    · rw [Braiding.wires]
      exact Matches.id (rowPort_full _ _ _)
    · intro P
      refine ⟨_, .wires _, ?_⟩
      rw [Braiding.wires]
      exact Matches.id (rowPort_view _ _ _ _)
  | @step e es t p q hp hq ih =>
    have hm := hd e (List.mem_cons_self ..)
    obtain ⟨D,hD⟩ := liftPrimitive k hp hm
    obtain ⟨E,hE,hE'⟩ := ih (fun a ha => hd a (List.mem_cons_of_mem _ ha))
    refine ⟨(Diagram.around (label σ y color) depth e D).stack E, ?_, ?_⟩
    · rw [Braiding.stack]
      exact (Diagram.full_around _ _ _ ((hD allDepths).on (selected_all depth e.move))).stack hE
    · intro P
      exact Captures.restrict_step (es := es) (t := t) P e hp hm D (hD P) (hE' P)

theorem layered_realizes {p} (h : Realizes σ x y z color es s t p)
    (hd : ∀ e ∈ es, Respects depth e.move) :
    ∃ D : Diagram (port σ y color depth s) (port σ y color depth t),
      Matches D.full (translate p) ∧
      ∀ P, Captures σ y color 0 (restrictEvents depth P es)
        (restrict depth P s) (restrict depth P t) (D.eval P) :=
  (Picture.realizes h).layered hd

theorem layered_twisted {p} (h : Twisted σ x y z color k es s t p log)
    (hd : ∀ e ∈ es, Respects depth e.move) :
    ∃ D : Diagram (port σ y color depth s) (port σ y color depth t),
      Matches D.full (translate p) ∧
      ∀ P, Captures σ y color k (restrictEvents depth P es)
        (restrict depth P s) (restrict depth P t) (D.eval P) :=
  (Picture.twisted h).layered hd

theorem Picture.compare {p q} (h : Picture σ y color k es s t p)
    (h' : Picture σ y color k fs s t q)
    (hd : ∀ e ∈ es, Respects depth e.move) (hd' : ∀ e ∈ fs, Respects depth e.move)
    (hi : ∀ d p' q', Picture σ y color k (restrictEvents depth (only d) es)
        (restrict depth (only d) s) (restrict depth (only d) t) p' →
      Picture σ y color k (restrictEvents depth (only d) fs)
        (restrict depth (only d) s) (restrict depth (only d) t) q' → Isotopic p' q') :
    Isotopic p q := by
  obtain ⟨D,hD,H⟩ := h.layered hd
  obtain ⟨E,hE,K⟩ := h'.layered hd'
  apply iso_of_translate
  apply (hD.cast hE).mp
  apply Diagram.ext
  intro d
  obtain ⟨p',hp',e⟩ := H (only d)
  obtain ⟨q',hq',f⟩ := K (only d)
  exact (e.cast f).mpr (translate_eq (hi d _ _ hp' hq'))

theorem Picture.compare_same {p q} (h : Picture σ y color k es s t p)
    (h' : Picture σ y color k fs s t q)
    (hd : ∀ e ∈ es, Respects depth e.move) (hd' : ∀ e ∈ fs, Respects depth e.move)
    (hi : ∀ d, restrictEvents depth (only d) es = restrictEvents depth (only d) fs) :
    Isotopic p q := by
  apply h.compare h' hd hd'
  intro d p' q' hp' hq'
  rw [hi d] at hp'
  rw [hp'.determined hq']
  exact .refl _

end LeanK6.Divisibility.Layering
end

