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

public import LeanK6.LinkInvariants.HeightIntervals.Through

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

namespace LeanK6.Divisibility.Slabs
open LinkPosition Set Filter Topology
open scoped Classical
variable {V : Type*} {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ}
    {i j k v : V} {a b c t u h : ℝ}

open Braiding LeanK6.Statements.Links Layering CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 160000
variable {C : Type}
variable {color : V → C} {D R K L A : V → ℤ} {s s' r r' l l' : List V}
    {es fs : List (Event V)}

variable [Finite V] {X' Y' Z' : V → ℝ} {t' u' : ℝ} {d : ℤ}
local notation "H" => depth σ x y z h

omit [Finite V] in
theorem between_cuts (a₀ : SectionAt σ x y z a X Y Z t s)
    (b₀ : SectionAt σ x y z b X Y Z u r) (v : V) :
    Y v ∈ Ioo t u ↔ y v ∈ Ioo a b := by
  refine ⟨fun g => ⟨?_,?_⟩,fun g => ⟨a₀.ctrl.bottom _ g.1,b₀.ctrl.top _ g.2⟩⟩
  · exact lt_of_not_ge (fun e => g.1.not_gt (a₀.ctrl.top v (e.lt_of_ne (a₀.clear v))))
  exact lt_of_not_ge (fun e => g.2.not_gt (b₀.ctrl.bottom v (e.lt_of_ne (b₀.clear v).symm)))

theorem Strip.one (S : Strip σ x y z h X Y Z t u es)
    (a₀ : SectionAt σ x y z a X Y Z t s) (b₀ : SectionAt σ x y z b X Y Z u r)
    (orient : up σ Y = up σ y) (vh : y v = h) (dv : H v = d) (vab : y v ∈ Ioo a b) :
    ∃ m, script (restrictEvents H (only d) (portion t u es)) = [bare m] ∧
      Kind σ y v m ∧ AtMove σ X Y Z (Y v) m := by
  obtain ⟨e,⟨me,et,ev⟩,_⟩ := S.trace.vertex S.regular S.center.short v
  have he : e ∈ portion t u es := mem_portion.mpr
    ⟨me,et.symm ▸ (between_cuts a₀ b₀ v).mpr vab⟩
  have action := (S.sound he).action
  exact ⟨_,S.script_single (S.choice_iff.mpr ⟨he,v,ev,vh,dv⟩),sort_vertex action ev orient,et ▸ action⟩

theorem Strip.none (S : Strip σ x y z h X Y Z t u es)
    (a₀ : SectionAt σ x y z a X Y Z t s) (b₀ : SectionAt σ x y z b X Y Z u r)
    (no : ¬ ∃ v, y v = h ∧ H v = d ∧ y v ∈ Ioo a b) :
    script (restrictEvents H (only d) (portion t u es)) = [] := by
  have m : Strip.picked d (portion t u es) H = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨v,hv,dv,gv⟩ := S.has_choice.mp ⟨e,he⟩
    exact no ⟨v,hv,dv,(between_cuts a₀ b₀ v).mp gv⟩
  change script ((Strip.picked _ _ _).map _) = []
  rw [m]
  rfl

theorem local_square (S : Strip σ x y z h X Y Z t u es) (T : Strip σ x y z h X' Y' Z' t' u' fs)
    (a₀ : SectionAt σ x y z a X Y Z t s) (b₀ : SectionAt σ x y z b X Y Z u r)
    (a₁ : SectionAt σ x y z a X' Y' Z' t' s') (b₁ : SectionAt σ x y z b X' Y' Z' u' r')
    (ha : Controls σ x y z h x y z a) (hb : Controls σ x y z h x y z b)
    (o : up σ Y = up σ y) (o' : up σ Y' = up σ y)
    (bal : ∀ v, Balance σ y K L A (shift σ y z X Y X' Y') v)
    {p q f g} (P : Picture σ y color K (portion t u es) s r p)
    (Q : Picture σ y color L (portion t' u' fs) s' r' q)
    (U : Swaps σ y color (elevation σ y z a) s s' f)
    (W : Swaps σ y color (elevation σ y z b) r r' g) :
    Square A f g p q := by
  apply by_parts P Q S.respects T.respects U W
    (switches a₀ a₁ S.center.space ha) (switches b₀ b₁ S.center.space hb)
  intro d p q f g P Q U W
  dsimp only at P Q
  by_cases e : ∃ v, y v = h ∧ H v = d ∧ y v ∈ Ioo a b
  · obtain ⟨v,hv,dv,gv⟩ := e
    obtain ⟨m,he,k,u⟩ := S.one a₀ b₀ o hv dv gv
    obtain ⟨m',he',k',u'⟩ := T.one a₁ b₁ o' hv dv gv
    rw [he] at P
    rw [he'] at Q
    exact along_vertex S.center.height S.center.short gv k k' u u' (bal v) P Q U W
  rw [S.none a₀ b₀ e] at P
  rw [T.none a₁ b₁ e] at Q
  exact through_square a₀ a₁ b₀ S.center.space ha P Q U W

end LeanK6.Divisibility.Slabs
end

