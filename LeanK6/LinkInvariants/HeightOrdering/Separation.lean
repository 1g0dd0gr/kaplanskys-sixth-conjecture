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
public import LeanK6.LinkInvariants.HeightOrdering.Finiteness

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

open Filter

variable {A B D E : Port C}

def Port.ordered (A : Port C) (l : ℤ) : ℕ → Row C
  | 0 => 1
  | n+1 => A.view (only (l+n)) * A.ordered l n

def Port.gather (A : Port C) (l : ℤ) : (n : ℕ) → A.view (band l n) ≅ A.ordered l n
  | 0 => eqToIso ((congrArg A.view (band_zero l)).trans A.view_none)
  | n+1 =>
    A.shuffle (band l (n+1)) (l+n) ≪≫
      pairIso (eqToIso (congrArg A.view (band_hi l n)))
        (eqToIso (congrArg A.view (band_lo l n)) ≪≫ A.gather l n)

def Port.sort (A : Port C) (n : ℕ) (h : A.view (wide n) = A.full) :
    A.full ≅ A.ordered (-(n : ℤ)) (2*n+1) :=
  eqToIso h.symm ≪≫ A.gather _ _

namespace Diagram

def graded (f : Diagram A B) (l : ℤ) : (n : ℕ) → A.ordered l n ⟶ B.ordered l n
  | 0 => 𝟙 (1 : Row C)
  | n+1 => f.atDepth (l+n) ⊚ f.graded l n

theorem eval_congr (f : Diagram A B) {P Q : Mask} (h : P = Q) :
    Matches (f.eval P) (f.eval Q) := by subst Q; rfl

theorem gather (f : Diagram A B) (l : ℤ) (n : ℕ) :
    f.eval (band l n) ≫ (B.gather l n).hom = (A.gather l n).hom ≫ f.graded l n := by
  induction n with
  | zero => exact ((f.eval_congr (band_zero l)).trans f.none).square _ _
  | succ n ih =>
    have eh := (f.eval_congr (band_hi l n)).square
      (congrArg A.view (band_hi l n)) (congrArg B.view (band_hi l n))
    have el := (f.eval_congr (band_lo l n)).square
      (congrArg A.view (band_lo l n)) (congrArg B.view (band_lo l n))
    have step : f.eval (lo (band l (n+1)) (l+n)) ≫
        (eqToIso (congrArg B.view (band_lo l n)) ≪≫ B.gather l n).hom =
        (eqToIso (congrArg A.view (band_lo l n)) ≪≫ A.gather l n).hom ≫ f.graded l n := by
      rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, el, Category.assoc, ih,
        Category.assoc]
    rw [Port.gather, Port.gather, graded, Iso.trans_hom, Iso.trans_hom, ← Category.assoc,
      f.separate, Category.assoc, Category.assoc]
    congr 1
    unfold pairIso
    dsimp only
    rw [both_comp, both_comp, eh, step]

theorem sort (f : Diagram A B) (n : ℕ) (h : Matches (f.eval (wide n)) f.full) :
    f.full ≫ (B.sort n h.tgt).hom =
      (A.sort n h.src).hom ≫ f.graded (-(n : ℤ)) (2*n+1) := by
  rw [Port.sort, Port.sort, Iso.trans_hom, Iso.trans_hom, ← Category.assoc,
    h.symm.square h.src.symm h.tgt.symm, Category.assoc, Category.assoc]
  exact congrArg _ (f.gather _ _)

theorem sorted_all (f : Diagram A B) :
    ∀ᶠ n in atTop, ∃ (ha : A.view (wide n) = A.full) (hb : B.view (wide n) = B.full),
      (A.sort n ha).inv ≫ f.full ≫ (B.sort n hb).hom = f.graded (-(n : ℤ)) (2*n+1) := by
  filter_upwards [f.large] with n h
  exact ⟨h.src,h.tgt,by rw [f.sort n h, Iso.inv_hom_id_assoc]⟩

theorem graded_matches {f : Diagram A B} {g : Diagram D E}
    (h : ∀ i, Matches (f.atDepth i) (g.atDepth i)) (l : ℤ) (n : ℕ) :
    Matches (f.graded l n) (g.graded l n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (h _).pair ih

theorem ext {f g : Diagram A B} (h : ∀ i, f.atDepth i = g.atDepth i) : f.full = g.full := by
  obtain ⟨n,hf,hg⟩ := (f.large.and g.large).exists
  apply (cancel_mono (B.sort n hf.tgt).hom).mp
  have e := (graded_matches (f := f) (g := g) (fun i => Matches.of_eq (h i))
    (-(n : ℤ)) (2*n+1)).eq
  rw [f.sort n hf, g.sort n hg, e]

end Diagram

theorem Port.ordered_eq (h : ∀ i, A.view (only i) = D.view (only i)) (l : ℤ) (n : ℕ) :
    A.ordered l n = D.ordered l n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ordered, ordered, h, ih]

def Port.reorder (A D : Port C) (n : ℕ) (ha : A.view (wide n) = A.full)
    (hd : D.view (wide n) = D.full) (h : ∀ i, A.view (only i) = D.view (only i)) :
    A.full ≅ D.full :=
  A.sort n ha ≪≫ eqToIso (Port.ordered_eq h (-(n : ℤ)) (2*n+1)) ≪≫ (D.sort n hd).symm

theorem Diagram.reorder {f : Diagram A B} {g : Diagram D E}
    (h : ∀ i, Matches (f.atDepth i) (g.atDepth i)) :
    ∀ᶠ n in atTop, ∃ (ha : A.view (wide n) = A.full) (hb : B.view (wide n) = B.full)
      (hd : D.view (wide n) = D.full) (he : E.view (wide n) = E.full),
      f.full ≫ (B.reorder E n hb he fun i => (h i).tgt).hom =
      (A.reorder D n ha hd fun i => (h i).src).hom ≫ g.full := by
  filter_upwards [f.large, g.large] with n hf hg
  refine ⟨hf.src,hf.tgt,hg.src,hg.tgt,?_⟩
  have s := (graded_matches h (-(n : ℤ)) (2*n+1)).square
    (Port.ordered_eq (fun i => (h i).src) _ _) (Port.ordered_eq (fun i => (h i).tgt) _ _)
  apply (cancel_mono (E.sort n hg.tgt).hom).mp
  simp only [Port.reorder, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, g.sort n hg, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, f.sort n hf, Category.assoc, s]

end LeanK6.Divisibility.Layering
end

