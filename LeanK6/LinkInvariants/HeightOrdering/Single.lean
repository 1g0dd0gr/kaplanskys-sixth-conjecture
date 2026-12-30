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
public import LeanK6.LinkInvariants.HeightOrdering.Isolated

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

open LinkPosition (Incident NoShort)

variable {u v : List V} {m n : Move V}

def Single (es : List (Event V)) : Prop :=
  es.Pairwise fun e f => e.move.vertex.isSome = true → f.move.vertex.isSome = true → False

def Thin (depth : V → ℤ) (es : List (Event V)) : Prop :=
  ∀ d, (restrictEvents depth (only d) es).length ≤ 1

theorem Single.of_heights
    (h : es.Pairwise fun e f => e.height < f.height)
    (k : ∀ e ∈ es, ∀ f ∈ es, e.move.vertex.isSome = true →
      f.move.vertex.isSome = true → e.height = f.height) : Single es :=
  h.imp_of_mem fun he hf lt v w => lt.ne (k _ he _ hf v w)

theorem Single.thin (h : Single es) (hi : ∀ e ∈ es, Isolated depth e) :
    Thin depth es := by
  induction es with
  | nil => exact fun _ => Nat.zero_le _
  | cons e es ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp h
    intro d
    rw [restrictEvents_cons]
    cases hs : selected depth (only d) e.move
    · exact ih b (fun f hf => hi f (List.mem_cons_of_mem _ hf)) d
    · have he := ((hi e (List.mem_cons_self ..)).selected_vertex d hs).1
      have hempty : restrictEvents depth (only d) es = [] := by
        have empty : (es.filter fun f => selected depth (only d) f.move) = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro f k
          obtain ⟨hf,hf'⟩ := List.mem_filter.mp k
          exact a f hf he ((hi f (List.mem_cons_of_mem _ hf)).selected_vertex d hf').1
        rw [restrictEvents, empty]
        rfl
      rw [hempty]
      exact le_rfl

theorem Thin.shape (h : Thin depth es) (hi : ∀ e ∈ es, Isolated depth e) (d : ℤ) :
    script (restrictEvents depth (only d) es) = [] ∨
    ∃ m, m.vertex.isSome = true ∧ script (restrictEvents depth (only d) es) = [bare m] := by
  have l := h d
  cases he : restrictEvents depth (only d) es with
  | nil => exact .inl rfl
  | cons e l' =>
    rw [he, List.length_cons] at l
    have nil : l' = [] := List.length_eq_zero_iff.mp (by omega)
    subst l'
    have hem : e ∈ restrictEvents depth (only d) es := he.symm ▸ List.mem_cons_self
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hem
    obtain ⟨hf,hs⟩ := List.mem_filter.mp hf
    exact .inr ⟨f.move,((hi f hf).selected_vertex d hs).1,
      congrArg (fun e => [e]) ((hi f hf).cut d hs)⟩

theorem incident_center {i j v w : V} (sh : NoShort σ)
    (hv : Incident σ v i j) (hw : Incident σ w i j) : v = w := by
  apply σ.symm.injective
  apply sh.edge_eq
  rw [σ.apply_symm_apply, σ.apply_symm_apply]
  unfold Incident LinkPosition.EdgeEq at hv hw
  unfold LinkPosition.EdgeEq
  grind

def AtCenter (σ : Equiv.Perm V) : Move V → Prop
  | .birth v i j | .death v i j | .pass v i j => Incident σ v i j
  | .cross .. => False

theorem AtCenter.changes (a : AtCenter σ m) (sh : NoShort σ) : m.src ≠ m.tgt := by
  cases m with
  | birth | death => simp [Move.src,Move.tgt]
  | pass v i j => exact fun h => Incident.ne a sh (List.cons.inj h).1
  | cross => contradiction

theorem AtCenter.determined (a : AtCenter σ m) (b : AtCenter σ n) (sh : NoShort σ)
    (hs : m.src = n.src) (ht : m.tgt = n.tgt) : m = n := by
  cases m <;> cases n <;> simp [AtCenter, Move.src, Move.tgt] at a b hs ht ⊢
  all_goals grind [incident_center]

theorem Picture.bare_shape {p} (a : Picture σ y color k [bare m] s t p)
    (hm : m.vertex.isSome = true) : AtCenter σ m ∧ s = m.src ∧ t = m.tgt := by
  have r := a.runs
  have c : ∀ {m} {p}, Primitive σ y color m p → m.vertex.isSome = true → AtCenter σ m := by
    rintro m' p' act
    cases act with
    | cup _ _ _ inc | cap _ _ _ inc | straight _ _ _ inc => exact fun _ => inc
    | over | under => intro h; contradiction
  refine ⟨?_,?_,?_⟩
  · cases a with
    | step e hp _ => exact c hp hm
  · exact r.1.trans (List.append_nil _)
  · exact (show (bare m).tgt = t from r.2).symm.trans (List.append_nil _)

theorem Picture.small_unique (sh : NoShort σ)
    {p q} (a : Picture σ y color k es s t p) (b : Picture σ y color k fs u v q)
    (hs : s = u) (ht : t = v)
    (he : es = [] ∨ ∃ m, m.vertex.isSome = true ∧ es = [bare m])
    (hf : fs = [] ∨ ∃ n, n.vertex.isSome = true ∧ fs = [bare n]) :
    Matches (translate p) (translate q) := by
  subst u v
  rcases he with rfl|⟨m,hm,rfl⟩ <;> rcases hf with rfl|⟨n,hn,rfl⟩
  · exact a.match_of_same b rfl rfl rfl
  · obtain ⟨c,rfl,rfl⟩ := b.bare_shape hn
    exact (c.changes sh a.runs).elim
  · obtain ⟨c,rfl,rfl⟩ := a.bare_shape hm
    exact (c.changes sh b.runs).elim
  · obtain ⟨c,h₁,h₂⟩ := a.bare_shape hm
    obtain ⟨d,h₃,h₄⟩ := b.bare_shape hn
    cases c.determined d sh (h₁.symm.trans h₃) (h₂.symm.trans h₄)
    exact a.match_of_same b rfl rfl rfl

theorem Picture.shuffle_thin {p q a b} (h : Picture σ y color k es s t p)
    (h' : Picture σ y color k fs u v q) (sh : NoShort σ)
    (hd : ∀ e ∈ es, Respects depth e.move) (hd' : ∀ e ∈ fs, Respects depth e.move)
    (ha : Swaps σ y color depth s u a) (hb : Swaps σ y color depth t v b)
    (hs : ∀ e ∈ es, Isolated depth e) (hs' : ∀ e ∈ fs, Isolated depth e)
    (hv : Thin depth es) (hv' : Thin depth fs) :
    Isotopic (.stack p b) (.stack a q) := by
  apply h.shuffle h' hd hd' ha hb
  intro d p' q' hp' hq'
  exact Picture.small_unique sh hp'.script hq'.script (ha.aligned d) (hb.aligned d)
    (hv.shape hs d) (hv'.shape hs' d)

theorem Picture.shuffle_single {p q a b} (h : Picture σ y color k es s t p)
    (h' : Picture σ y color k fs u v q) (sh : NoShort σ)
    (hd : ∀ e ∈ es, Respects depth e.move) (hd' : ∀ e ∈ fs, Respects depth e.move)
    (ha : Swaps σ y color depth s u a) (hb : Swaps σ y color depth t v b)
    (hs : ∀ e ∈ es, Isolated depth e) (hs' : ∀ e ∈ fs, Isolated depth e)
    (hv : Single es) (hv' : Single fs) :
    Isotopic (.stack p b) (.stack a q) :=
  h.shuffle_thin h' sh hd hd' ha hb hs hs' (hv.thin hs) (hv'.thin hs')

theorem Picture.compare_single {p q} (h : Picture σ y color k es s t p)
    (h' : Picture σ y color k fs s t q) (sh : NoShort σ)
    (hd : ∀ e ∈ es, Respects depth e.move) (hd' : ∀ e ∈ fs, Respects depth e.move)
    (hs : ∀ e ∈ es, Isolated depth e) (hs' : ∀ e ∈ fs, Isolated depth e)
    (hv : Single es) (hv' : Single fs) : Isotopic p q :=
  .trans (.symm (.stack_wires _))
    (.trans (h.shuffle_single h' sh hd hd' (.wires _) (.wires _) hs hs' hv hv') (.wires_stack _))

end LeanK6.Divisibility.Layering
end

