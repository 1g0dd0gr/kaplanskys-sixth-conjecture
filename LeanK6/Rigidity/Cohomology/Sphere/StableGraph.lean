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

public import LeanK6.Rigidity.Cohomology.Sphere.StableLimit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
open Set Filter Metric Topology
open scoped Topology Classical BigOperators
section GlobalGraph
open scoped OnePoint
variable {J : Type} [Fintype J] {z : J → ℂ → ℂ} (T : ExpansionData z)

abbrev Component := {C : Finset J // T.Active C}
def graph (t : ℂ) : Set (T.Component → OnePoint ℂ) :=
  {s | ∀ (P C : T.Component), ∀ e : T.Parent P.val C.val, (s P,s C) ∈ T.edgeFiber e t}

def globalCoord (C : T.Component) (t : ℂ) (nt : t ≠ 0) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  Rotate.Node.affine (C.property.center t) (t ^ T.splitDepth C.val) (pow_ne_zero _ nt)

theorem globalCoord_edge {P C : T.Component} (e : T.Parent P.val C.val)
    {t : ℂ} (nt : t ≠ 0) (x y : OnePoint ℂ) :
    (x,y) ∈ T.edgeFiber e t ↔ T.globalCoord P t nt x = T.globalCoord C t nt y := by
  rw [edgeFiber,Rotate.Node.mem_graph _ (pow_ne_zero _ nt)]
  have H (u : OnePoint ℂ) : T.globalCoord P t nt
      (Rotate.Node.affine (e.offset t) (t ^ (T.splitDepth C.val - T.splitDepth P.val)) (pow_ne_zero _ nt) u) = T.globalCoord C t nt u := by
    induction u using OnePoint.rec with
    | infty => rfl
    | coe u =>
      apply congrArg (fun v : ℂ => (v : OnePoint ℂ))
      change P.property.center t + t ^ T.splitDepth P.val *
          (e.offset t + t ^ (T.splitDepth C.val - T.splitDepth P.val) * u) =
        C.property.center t + t ^ T.splitDepth C.val * u
      rw [e.center_eq C.property]
      have E : t ^ T.splitDepth C.val =
          t ^ T.splitDepth P.val * t ^ (T.splitDepth C.val - T.splitDepth P.val) := by
        rw [← pow_add,Nat.add_sub_of_le (e.depth_lt C.property).le]
      rw [E]
      ring
  rw [← H]
  exact (T.globalCoord P t nt).injective.eq_iff.symm

variable (A : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card)
def rootComponent : T.Component := ⟨Finset.univ,T.root_active A⟩

theorem graph_const {t : ℂ} (nt : t ≠ 0) (s : T.graph t) (C : T.Component) :
    T.globalCoord C t nt (s.val C) =
      T.globalCoord (T.rootComponent A) t nt (s.val (T.rootComponent A)) := by
  induction k : T.splitDepth C.val using Nat.strong_induction_on generalizing C with
  | ind k ih =>
    by_cases r : C.val = Finset.univ
    · have eq : C = T.rootComponent A := Subtype.ext r
      rw [eq]
    · obtain ⟨P,e⟩ := C.property.exists_parent r
      let P' : T.Component := ⟨P,e.active⟩
      have ed := (T.globalCoord_edge (P:=P') (C:=C) e nt _ _).mp (s.property P' C e)
      rw [←ed]
      apply ih _ ((e.depth_lt C.property).trans_eq k) P' rfl

def graphSmooth {t : ℂ} (nt : t ≠ 0) : OnePoint ℂ ≃ₜ T.graph t where
  toFun x := ⟨fun C => (T.globalCoord C t nt).symm x,fun P C e =>
    (T.globalCoord_edge e nt _ _).mpr (by simp)⟩
  invFun s := T.globalCoord (T.rootComponent A) t nt (s.val (T.rootComponent A))
  left_inv x := (T.globalCoord (T.rootComponent A) t nt).apply_symm_apply x
  right_inv s := Subtype.ext (funext fun C => by
    apply (T.globalCoord C t nt).injective
    rw [Homeomorph.apply_symm_apply]
    exact (T.graph_const A nt s C).symm)
  continuous_toFun := (continuous_pi fun C => (T.globalCoord C t nt).symm.continuous).subtype_mk _
  continuous_invFun := (T.globalCoord (T.rootComponent A) t nt).continuous.comp
    ((continuous_apply _).comp continuous_subtypeVal)

theorem graph_mark_sections :
    ∃ r : ℝ, 0 < r ∧ r ≤ T.radius ∧
      (∀ i, ContinuousOn (fun t (C : T.Component) => T.componentSection C.property i t)
        (ball (0 : ℂ) r)) ∧
      ∀ t ∈ ball (0 : ℂ) r, ∀ i, (fun (C : T.Component) => T.componentSection C.property i t) ∈ T.graph t := by
  obtain ⟨r,hr,tr,S,H⟩ := T.edge_mark_disk
  exact ⟨r,hr,tr,fun i => continuousOn_pi.mpr fun C => S _ C.property i,
    fun t ht i P C e => (H _ _ e C.property i t ht).1⟩

end GlobalGraph


section CentralComponents
open scoped OnePoint
variable {J : Type} [Fintype J] {z : J → ℂ → ℂ} (T : ExpansionData z)

theorem component_depth_le_of_inter {C D : T.Component} {i : J}
    (hi : i ∈ C.val) (hj : i ∈ D.val)
    (le : T.splitDepth C.val ≤ T.splitDepth D.val) :
    D.val ⊆ C.val := by
  rw [←C.property.branch_splitDepth hi,←D.property.branch_splitDepth hj]
  exact T.branch_antitone i le

theorem component_ssubset_depth {C D : T.Component} (h : C.val ⊂ D.val) :
    T.splitDepth D.val < T.splitDepth C.val := by
  obtain ⟨i,hi⟩ := C.property.nonempty
  by_contra! H
  exact (Finset.ssubset_iff_subset_ne.mp h).2
    (Finset.Subset.antisymm (Finset.ssubset_iff_subset_ne.mp h).1
      (T.component_depth_le_of_inter hi (h.subset hi) H))

theorem routeChild_exists {C P : T.Component} (lt : C.val ⊂ P.val) :
    ∃ D : Finset J, T.Parent P.val D ∧ C.val ⊆ D := by
  obtain ⟨i,hi⟩ := C.property.nonempty
  let D := T.branch (T.splitDepth P.val+1) i
  refine ⟨D,P.property.child (lt.subset hi),?_⟩
  rw [← C.property.branch_splitDepth hi]
  exact T.branch_antitone i (T.component_ssubset_depth lt)

def routeChild {C P : T.Component} (lt : C.val ⊂ P.val) : Finset J :=
  Classical.choose (T.routeChild_exists lt)
theorem routeChild_parent {C P : T.Component} (lt : C.val ⊂ P.val) :
    T.Parent P.val (T.routeChild lt) :=
  (Classical.choose_spec (T.routeChild_exists lt)).1
theorem routeChild_contains {C P : T.Component} (lt : C.val ⊂ P.val) :
    C.val ⊆ T.routeChild lt :=
  (Classical.choose_spec (T.routeChild_exists lt)).2

theorem routeChild_unique {C P : T.Component} (lt : C.val ⊂ P.val)
    {D : Finset J} (e : T.Parent P.val D) (sub : C.val ⊆ D) :
    T.routeChild lt = D := by
  obtain ⟨i,hi⟩ := C.property.nonempty
  rw [←(T.routeChild_parent lt).branch_eq (T.routeChild_contains lt hi),← e.branch_eq (sub hi)]

/-- The central copy for C, with constant coordinates on all other components:
the relevant child attachment on proper ancestors, infinity elsewhere. -/
theorem childCoeff_congr {P C D : Finset J} (a : T.Parent P C) (b : T.Parent P D)
    (eq : C = D) : a.childCoeff = b.childCoeff := by
  subst D
  rfl

theorem childCoeff_inj {P C D : Finset J} (a : T.Parent P C) (b : T.Parent P D)
    (eq : a.childCoeff = b.childCoeff) : C = D :=
  a.eq_filter.trans (by rw [eq]; exact b.eq_filter.symm)

def centralCopy (C : T.Component) (a : OnePoint ℂ) (P : T.Component) : OnePoint ℂ :=
  if P = C then a else
    if h : C.val ⊂ P.val then ↑(T.routeChild_parent h).childCoeff else ∞

theorem centralCopy_at (C : T.Component) (a : OnePoint ℂ) :
    T.centralCopy C a C = a := ite_eq_left rfl

theorem centralCopy_mem (C : T.Component) (a : OnePoint ℂ) :
    T.centralCopy C a ∈ T.graph 0 := by
  intro P D e
  apply (T.edge_central e D.property _).mpr
  by_cases H : C.val ⊆ D.val
  · have h : C.val ⊂ P.val := Finset.ssubset_of_subset_of_ssubset H e.ssubset
    have ne : P ≠ C := fun eq => h.ne (congrArg Subtype.val eq).symm
    left
    change T.centralCopy C a P = _
    rw [centralCopy,ite_eq_right ne,dite_eq_left h]
    apply congrArg ((↑) : ℂ → OnePoint ℂ)
    have ee : T.routeChild h = D.val := T.routeChild_unique h e H
    exact T.childCoeff_congr (T.routeChild_parent h) e ee
  · have ne : D ≠ C := fun e => H (e ▸ Finset.Subset.rfl)
    have hn : ¬ C.val ⊂ D.val := fun e => H e.subset
    right
    exact (ite_eq_right ne).trans (dite_eq_right hn)

def centralComponent (C : T.Component) : C(OnePoint ℂ, T.graph 0) where
  toFun a := ⟨T.centralCopy C a,T.centralCopy_mem C a⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro P
    by_cases e : P = C
    · simpa [centralCopy,e] using! (continuous_id : Continuous (id : OnePoint ℂ → OnePoint ℂ))
    · have H (a : OnePoint ℂ) : T.centralCopy C a P = T.centralCopy C ∞ P := by
        simp [centralCopy,e]
      convert (continuous_const : Continuous (fun _ : OnePoint ℂ => T.centralCopy C ∞ P)) using 1
      exact funext H

theorem centralComponent_injective (C : T.Component) :
    Function.Injective (T.centralComponent C) := by
  intro a b e
  have h := congrArg (fun x : T.graph 0 => x.val C) e
  change T.centralCopy C a C = T.centralCopy C b C at h
  rwa [T.centralCopy_at,T.centralCopy_at] at h

theorem central_parent_value (s : T.graph 0) {P C : T.Component}
    (e : T.Parent P.val C.val) (finite : s.val C ≠ ∞) :
    s.val P = ↑e.childCoeff :=
  ((T.edge_central e C.property _).mp (s.property P C e)).resolve_right finite

theorem central_ancestor_value (s : T.graph 0) (C : T.Component) (finite : s.val C ≠ ∞)
    (P : T.Component) (lt : C.val ⊂ P.val) :
    s.val P = ↑(T.routeChild_parent lt).childCoeff := by
  induction k : T.splitDepth C.val - T.splitDepth P.val using Nat.strong_induction_on generalizing P with
  | ind k ih =>
    let E := T.routeChild lt
    let e := T.routeChild_parent lt
    have sub : C.val ⊆ E := T.routeChild_contains lt
    by_cases eq : C.val = E
    · have e' : T.Parent P.val C.val := eq.symm ▸ e
      have h : s.val P = ↑e'.childCoeff := T.central_parent_value s e' finite
      have ee : e'.childCoeff = e.childCoeff := T.childCoeff_congr e' e eq
      rw [ee] at h
      exact h
    · have HH : T.Active E := (e.singleton_or_active).resolve_left (by
        rintro ⟨i,ei⟩
        have hl := Finset.card_le_card sub
        rw [show E = {i} from ei,Finset.card_singleton] at hl
        have hc := C.property.1
        omega)
      let Q : T.Component := ⟨E,HH⟩
      have H : C.val ⊂ Q.val := Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩
      have kt : T.splitDepth C.val - T.splitDepth Q.val <
          T.splitDepth C.val - T.splitDepth P.val := by
        have qlt := T.component_ssubset_depth H
        have plt := e.depth_lt HH
        change T.splitDepth P.val < T.splitDepth Q.val at plt
        omega
      have qfin : s.val Q ≠ ∞ := by
        rw [ih _ (kt.trans_eq k) Q H rfl]
        exact OnePoint.coe_ne_infty _
      exact T.central_parent_value s e qfin
theorem central_finite_ancestor (A : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card)
    (s : T.graph 0) (C : T.Component) (fc : s.val C ≠ ∞)
    (maximal : ∀ D : T.Component, s.val D ≠ ∞ → T.splitDepth D.val ≤ T.splitDepth C.val)
    (D : T.Component) (fd : s.val D ≠ ∞) : C.val ⊆ D.val := by
  induction k : T.splitDepth D.val using Nat.strong_induction_on generalizing D with
  | ind k ih =>
    by_cases rt : D.val = Finset.univ
    · rw [rt]; exact Finset.subset_univ _
    obtain ⟨P,e⟩ := D.property.exists_parent rt
    let P' : T.Component := ⟨P,e.active⟩
    have pv : s.val P' = ↑e.childCoeff := T.central_parent_value s e fd
    have ps : C.val ⊆ P := ih _ ((e.depth_lt D.property).trans_eq k) P'
      (pv ▸ OnePoint.coe_ne_infty _) rfl
    have pnc : C.val ≠ P := by
      intro eq
      have H := e.depth_lt D.property
      have Q := maximal D fd
      rw [←eq] at H
      omega
    have pc : C.val ⊂ P'.val := Finset.ssubset_iff_subset_ne.mpr ⟨ps,pnc⟩
    have eq : (T.routeChild_parent pc).childCoeff = e.childCoeff :=
      OnePoint.coe_injective ((T.central_ancestor_value s C fc P' pc).symm.trans pv)
    have ee := T.childCoeff_inj (T.routeChild_parent pc) e eq
    exact ee ▸ T.routeChild_contains pc

theorem central_union (A : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card) :
    T.graph 0 = ⋃ C : T.Component, Set.range (T.centralCopy C) := by
  ext y
  constructor
  · intro hy
    let s : T.graph 0 := ⟨y,hy⟩
    let S : Finset T.Component := Finset.univ.filter (fun C => s.val C ≠ ∞)
    by_cases ne : S.Nonempty
    · obtain ⟨C,hC,max⟩ := Finset.exists_max_image S (fun C => T.splitDepth C.val) ne
      have fc : s.val C ≠ ∞ := (Finset.mem_filter.mp hC).2
      have H (D : T.Component) (hd : s.val D ≠ ∞) :
          T.splitDepth D.val ≤ T.splitDepth C.val :=
        max D (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩)
      refine Set.mem_iUnion.mpr ⟨C,s.val C,?_⟩
      funext D
      by_cases eq : D=C
      · subst D; exact T.centralCopy_at C _
      by_cases sub : C.val ⊂ D.val
      · rw [centralCopy,ite_eq_right eq,dite_eq_left sub]
        exact (T.central_ancestor_value s C fc D sub).symm
      · rw [centralCopy,ite_eq_right eq,dite_eq_right sub]
        have hh : ¬ s.val D ≠ ∞ := by
          intro fd
          exact sub (Finset.ssubset_iff_subset_ne.mpr ⟨T.central_finite_ancestor A s C fc H D fd,
            fun cv => eq (Subtype.ext cv.symm)⟩)
        exact (not_ne_iff.mp hh).symm
    · let C := T.rootComponent A
      refine Set.mem_iUnion.mpr ⟨C,∞,?_⟩
      funext D
      have hd : s.val D = ∞ := by
        by_contra hs
        exact ne ⟨D,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩⟩
      have hx : ¬ C.val ⊂ D.val := by
        intro nx
        exact nx.ne (Finset.Subset.antisymm nx.subset (Finset.subset_univ D.val))
      change T.centralCopy C ∞ D = s.val D
      rw [hd]
      by_cases eq : D=C <;> simp [centralCopy,eq,hx]
  · rintro h
    obtain ⟨C,a,rfl⟩ := Set.mem_iUnion.mp h
    exact T.centralCopy_mem C a


end CentralComponents

end LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
