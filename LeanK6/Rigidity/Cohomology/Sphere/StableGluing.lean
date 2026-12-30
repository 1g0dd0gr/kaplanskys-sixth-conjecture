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

public import LeanK6.Rigidity.Cohomology.Sphere.StableGraph

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
open Set Filter Metric Topology
open scoped Topology Classical BigOperators
section TreeGluing
open scoped OnePoint
variable {J : Type} [Fintype J] {z : J → ℂ → ℂ} (T : ExpansionData z)

theorem parent_ancestor_subset {P C E : T.Component} (e : T.Parent P.val C.val)
    (lt : C.val ⊂ E.val) : P.val ⊆ E.val := by
  obtain ⟨i,hi⟩ := C.property.nonempty
  have hp := e.subset hi
  have he := lt.subset hi
  by_cases le : T.splitDepth E.val ≤ T.splitDepth P.val
  · exact T.component_depth_le_of_inter he hp le
  · have n : T.splitDepth P.val+1 ≤ T.splitDepth E.val := by omega
    have s := T.branch_antitone i n
    rw [E.property.branch_splitDepth he,e.branch_eq hi] at s
    exact False.elim (lt.ne (Finset.Subset.antisymm lt.subset s))

theorem centralGlue {P C : T.Component} (e : T.Parent P.val C.val) :
    T.centralCopy P (↑e.childCoeff) = T.centralCopy C ∞ := by
  funext D
  by_cases hp : D=P
  · subst D
    rw [T.centralCopy_at, centralCopy,ite_eq_right (fun q => e.ssubset.ne (congrArg Subtype.val q).symm),
      dite_eq_left e.ssubset]
    apply congrArg ((↑) : ℂ → OnePoint ℂ)
    exact T.childCoeff_congr e (T.routeChild_parent e.ssubset)
      (T.routeChild_unique e.ssubset e Subset.rfl).symm
  by_cases hc : D=C
  · subst D
    rw [T.centralCopy_at,centralCopy,ite_eq_right hp]
    have H : ¬P.val ⊂ C.val := fun q =>
      e.ssubset.ne (Finset.Subset.antisymm e.subset q.subset)
    exact dite_eq_right H
  by_cases H : P.val ⊂ D.val
  · have h : C.val ⊂ D.val := e.ssubset.trans H
    rw [centralCopy,centralCopy,ite_eq_right hp,ite_eq_right hc,dite_eq_left H,dite_eq_left h]
    apply congrArg ((↑) : ℂ → OnePoint ℂ)
    exact T.childCoeff_congr _ _
      (T.routeChild_unique h (T.routeChild_parent H) (e.subset.trans (T.routeChild_contains H))).symm
  · have h : ¬C.val ⊂ D.val := fun q =>
      H (Finset.ssubset_iff_subset_ne.mpr ⟨T.parent_ancestor_subset e q,fun eq => hp (Subtype.ext eq.symm)⟩)
    simp [centralCopy,hp,hc,H,h]

theorem centralCopy_finite_sub {C D : T.Component} {a : OnePoint ℂ}
    (h : T.centralCopy C a D ≠ ∞) : C.val ⊆ D.val := by
  by_cases e : D=C
  · subst D; exact Subset.rfl
  by_cases lt : C.val ⊂ D.val
  · exact lt.subset
  exact False.elim (h (by simp [centralCopy,e,lt]))

theorem centralCopy_finite_unique {C D : T.Component} {a b : OnePoint ℂ}
    (ha : a ≠ ∞) (hb : b ≠ ∞) (e : T.centralCopy C a = T.centralCopy D b) :
    C = D ∧ a = b := by
  have h₁ : T.centralCopy D b C ≠ ∞ := by rw [←e,T.centralCopy_at]; exact ha
  have h₂ : T.centralCopy C a D ≠ ∞ := by rw [e,T.centralCopy_at]; exact hb
  have same : C=D := Subtype.ext (Finset.Subset.antisymm
    (T.centralCopy_finite_sub h₂) (T.centralCopy_finite_sub h₁))
  subst D
  exact ⟨rfl,by simpa only [T.centralCopy_at] using! congrFun e C⟩

variable (A : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card)

theorem centralCopy_const_root :
    T.centralCopy (T.rootComponent A) ∞ = fun _ => ∞ := by
  funext D
  have h : ¬(T.rootComponent A).val ⊂ D.val := fun q =>
    q.ne (Finset.Subset.antisymm q.subset (Finset.subset_univ _))
  by_cases e : D=T.rootComponent A <;> simp [centralCopy,e,h]

include A in
theorem central_intersection {C D : T.Component} (ne : C ≠ D) (a b : OnePoint ℂ) :
    T.centralCopy C a = T.centralCopy D b ↔
      (∃ e : T.Parent C.val D.val, a = ↑e.childCoeff ∧ b=∞) ∨
      (∃ e : T.Parent D.val C.val, b = ↑e.childCoeff ∧ a=∞) := by
  constructor
  · intro eq
    by_cases ha : a=∞
    · subst a
      by_cases hb : b=∞
      · subst b
        have root_or_parent (E : T.Component) : E = T.rootComponent A ∨
            ∃ P : T.Component, T.Parent P.val E.val := by
          by_cases h : E.val=Finset.univ
          · exact Or.inl (Subtype.ext h)
          · obtain ⟨P,p⟩ := E.property.exists_parent h
            exact Or.inr ⟨⟨P,p.active⟩,p⟩
        rcases root_or_parent C with c|⟨P,c⟩ <;>
          rcases root_or_parent D with d|⟨Q,d⟩
        · exact (ne (c.trans d.symm)).elim
        · rw [c,T.centralCopy_const_root A,←T.centralGlue d] at eq
          exact (OnePoint.coe_ne_infty _ (by
            simpa only [T.centralCopy_at] using! (congrFun eq Q).symm)).elim
        · rw [d,T.centralCopy_const_root A,←T.centralGlue c] at eq
          exact (OnePoint.coe_ne_infty _ (by
            simpa only [T.centralCopy_at] using! congrFun eq P)).elim
        · rw [←T.centralGlue c,←T.centralGlue d] at eq
          obtain ⟨same,h⟩ := T.centralCopy_finite_unique (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _) eq
          subst Q
          exact (ne (Subtype.ext (T.childCoeff_inj c d (OnePoint.coe_injective h)))).elim
      · have ncr : C.val ≠ Finset.univ := by
          intro ce
          have ce' : C=T.rootComponent A := Subtype.ext ce
          rw [ce',T.centralCopy_const_root A] at eq
          exact hb (by simpa only [T.centralCopy_at] using! (congrFun eq D).symm)
        obtain ⟨P,e⟩ := C.property.exists_parent ncr
        let P' : T.Component := ⟨P,e.active⟩
        have E : T.centralCopy P' (↑e.childCoeff) = T.centralCopy D b := (T.centralGlue e).trans eq
        obtain ⟨rfl,v⟩ := T.centralCopy_finite_unique (OnePoint.coe_ne_infty _) hb E
        exact Or.inr ⟨e,v.symm,rfl⟩
    · by_cases hb : b=∞
      · subst b
        have ndr : D.val ≠ Finset.univ := by
          intro de
          have de' : D=T.rootComponent A := Subtype.ext de
          rw [de',T.centralCopy_const_root A] at eq
          exact ha (by simpa only [T.centralCopy_at] using! congrFun eq C)
        obtain ⟨P,e⟩ := D.property.exists_parent ndr
        let P' : T.Component := ⟨P,e.active⟩
        have E : T.centralCopy C a = T.centralCopy P' (↑e.childCoeff) := eq.trans (T.centralGlue e).symm
        obtain ⟨same,v⟩ := T.centralCopy_finite_unique ha (OnePoint.coe_ne_infty _) E
        subst C
        exact Or.inl ⟨e,v,rfl⟩
      · exact (ne (T.centralCopy_finite_unique ha hb eq).1).elim
  · rintro (⟨e,rfl,rfl⟩ | ⟨e,rfl,rfl⟩)
    · exact T.centralGlue e
    · exact (T.centralGlue e).symm

end TreeGluing

section FrameRenormalization
variable {J : Type} [Fintype J] {z v : J → ℂ → ℂ}
variable (T : ExpansionData z)
variable (anchors : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card)
theorem terminal_renormalized_frame (L : Mark.FrameLaurent v) (i : J) {t : ℂ}
    (ht : t ∈ ball (0 : ℂ) (min L.radius T.radius)) (nt : t ≠ 0) :
    HasDerivAt (fun u : ℂ => (z i t +
      u * (v i t / t ^ (L.exp i - (T.terminalDepth anchors i : ℤ))) -
        (T.terminal_parent anchors i).active.center t) / t ^ T.terminalDepth anchors i)
      (L.factor i t) 0 := by
  have htL := ball_subset_ball (min_le_left _ _) ht
  let q := t ^ (L.exp i - (T.terminalDepth anchors i : ℤ))
  have nq : q ≠ 0 := zpow_ne_zero _ nt
  have e : HasDerivAt (fun u : ℂ => z i t + u * (v i t/q)) (v i t/q) 0 := by
    simpa only [one_mul] using! (((hasDerivAt_id' (0 : ℂ)).mul_const (v i t/q)).const_add (z i t))
  have he : v i t/q/(t ^ T.terminalDepth anchors i) = L.factor i t := by
    calc
      _ = (v i t/(t ^ T.terminalDepth anchors i))/q := by rw [div_div,div_div,mul_comm q]
      _ = _ := by
        change T.terminalFrame anchors (v:=v) i t / q = _
        rw [T.terminal_frame_exp anchors L i htL nt,mul_div_cancel_left₀ _ nq]
  rw [←he]
  exact (e.sub_const _).div_const _


end FrameRenormalization
section TotalGraph
open scoped OnePoint
variable {J : Type} [Fintype J] {z : J → ℂ → ℂ} (T : ExpansionData z)

def totalGraph : Set (ℂ × (T.Component → OnePoint ℂ)) := {p | p.2 ∈ T.graph p.1}

/-- The sections of the simultaneous family are defined over a common parameter disk. -/
theorem total_mark_sections :
    ∃ (r : ℝ), 0 < r ∧ r ≤ T.radius ∧
      ∃ s : J → C(Metric.ball (0 : ℂ) r,T.totalGraph),
        ∀ i t, (s i t).val = (t.val,fun (C : T.Component) => T.componentSection C.property i t.val) := by
  obtain ⟨r,hr,le,M,H⟩ := T.graph_mark_sections
  let s : J → C(Metric.ball (0 : ℂ) r,T.totalGraph) := fun i =>
    ⟨fun t => ⟨(t.val,fun C => T.componentSection C.property i t.val),H _ t.property i⟩,
      (continuous_subtypeVal.prodMk (M i).restrict).subtype_mk _⟩
  exact ⟨r,hr,le,s,fun _ _ => rfl⟩

theorem centralComponent_embedding (C : T.Component) :
    Topology.IsEmbedding (T.centralComponent C) :=
  ((T.centralComponent C).continuous.isClosedEmbedding (T.centralComponent_injective C)).isEmbedding

end TotalGraph

end LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
