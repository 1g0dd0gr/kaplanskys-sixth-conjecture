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

public import Mathlib.Tactic.LinearCombination
public import LeanK6.Rigidity.Cohomology.Sphere.Plumbing
public import LeanK6.Rigidity.Cohomology.Sphere.Node
public import LeanK6.Rigidity.Cohomology.Sphere.Sites

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
open Filter Set Metric Topology
open scoped Topology Classical BigOperators
namespace LeanK6.PeriodMaps.Sphere.Geo
namespace Cluster.ExpansionData

theorem constant_term {J : Type*} {z : J → ℂ → ℂ} (T : ExpansionData z) (i : J) :
    T.coeff i 0 = z i 0 := by
  have e := (T.formula i 0 (mem_ball_self T.radius_pos)).2
  rw [zero_pow (Nat.succ_ne_zero _),zero_mul,add_zero] at e
  rw [jet, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))] at e
  · simpa using! e.symm
  · intro j _ hj
    simp [zero_pow hj]

section Frames
variable {J : Type} [Fintype J] {z v : J → ℂ → ℂ}
variable (T : ExpansionData z)
variable (anchors : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card)

def terminal (i : J) : Finset J :=
  Classical.choose (T.existsUnique_parent_singleton anchors i).exists

theorem terminal_parent (i : J) : T.Parent (T.terminal anchors i) {i} :=
  Classical.choose_spec (T.existsUnique_parent_singleton anchors i).exists

theorem mem_terminal (i : J) : i ∈ T.terminal anchors i :=
  (T.terminal_parent anchors i).subset (Finset.mem_singleton_self i)

def terminalDepth (i : J) : ℕ := T.splitDepth (T.terminal anchors i)

def terminalCoord (i : J) (t : ℂ) : ℂ :=
  (T.terminal_parent anchors i).active.coord i t

def terminalFrame (i : J) (t : ℂ) : ℂ :=
  v i t / t ^ T.terminalDepth anchors i

theorem terminal_frame_exp (L : Mark.FrameLaurent v) (i : J) {t : ℂ}
    (ht : t ∈ ball (0 : ℂ) L.radius) (nt : t ≠ 0) :
    T.terminalFrame anchors (v:=v) i t =
      t ^ (L.exp i - (T.terminalDepth anchors i : ℤ)) * L.factor i t := by
  unfold terminalFrame
  rw [(L.data i).eq_mul t ht nt, zpow_sub₀ nt, zpow_natCast]
  ring

theorem terminal_derivative (i : J) {t : ℂ} (ht : t ∈ ball (0 : ℂ) T.radius) (nt : t ≠ 0) :
    HasDerivAt (fun u : ℂ => (z i t + u * v i t -
      (T.terminal_parent anchors i).active.center t) / t ^ T.terminalDepth anchors i)
      (T.terminalFrame anchors (v:=v) i t) 0 ∧
    (z i t - (T.terminal_parent anchors i).active.center t) / t ^ T.terminalDepth anchors i =
      T.terminalCoord anchors i t := by
  refine ⟨?_,((T.terminal_parent anchors i).active.coord_inside (T.mem_terminal anchors i) ht nt).symm⟩
  have e : HasDerivAt (fun u : ℂ => z i t + u * v i t) (v i t) 0 := by
    simpa only [one_mul] using! (((hasDerivAt_id' (0 : ℂ)).mul_const (v i t)).const_add (z i t))
  exact (e.sub_const _).div_const _

theorem terminal_frames (L : Mark.FrameLaurent v) :
    ∀ i, Mark.MeromorphicFrameRatio (T.terminalFrame anchors (v:=v) i) L.radius
      (L.exp i - (T.terminalDepth anchors i : ℤ)) (L.factor i) := by
  intro i
  exact ⟨(L.data i).analytic,(L.data i).nonzero,
    fun t h nt => T.terminal_frame_exp anchors L i h nt⟩

theorem terminal_regular_frame (L : Mark.FrameLaurent v) (i : J)
    (e : L.exp i = (T.terminalDepth anchors i : ℤ)) :
    AnalyticOnNhd ℂ (L.factor i) (ball (0 : ℂ) L.radius) ∧
      L.factor i 0 ≠ 0 ∧
      ∀ t ∈ ball (0 : ℂ) L.radius, t ≠ 0 →
        T.terminalFrame anchors (v:=v) i t = L.factor i t := by
  refine ⟨(L.data i).analytic,(L.data i).nonzero _ (mem_ball_self L.radius_pos),?_⟩
  intro t ht nt
  rw [T.terminal_frame_exp anchors L i ht nt,e,sub_self,zpow_zero,one_mul]
end Frames
section Components
open scoped OnePoint
variable {J : Type} [Fintype J] {z v : J → ℂ → ℂ}
variable (T : ExpansionData z)

def componentSection {C : Finset J} (hC : T.Active C) (i : J) (t : ℂ) : OnePoint ℂ :=
  if i ∈ C then ↑(hC.coord i t) else Rotate.Node.reciprocal (hC.coord i t)

theorem componentSection_central {C : Finset J} (hC : T.Active C) (i : J) :
    T.componentSection hC i 0 =
      if i ∈ C then ↑(T.coeff i (T.splitDepth C)) else ∞ := by
  unfold componentSection
  by_cases hi : i ∈ C
  · simp [hi,hC.coord_inside_zero hi]
  · simp [hi,(hC.reciprocal_extension hi).2.1,Rotate.Node.reciprocal]

theorem componentSection_disk :
    ∃ r : ℝ, 0 < r ∧ r ≤ T.radius ∧
      ∀ C (hC : T.Active C) i,
        ContinuousOn (T.componentSection hC i) (ball (0 : ℂ) r) ∧
        ∀ t ∈ ball (0 : ℂ) r, t ≠ 0 →
          T.componentSection hC i t = ↑((z i t-hC.center t)/t^T.splitDepth C) := by
  obtain ⟨r,hr,le,S⟩ := T.component_disk
  refine ⟨r,hr,le,fun C hC i => ?_⟩
  obtain ⟨an,hi,ho⟩ := S C hC i
  by_cases H : i ∈ C
  · have e : T.componentSection hC i = (OnePoint.some ∘ hC.coord i) :=
      funext fun t => ite_eq_left H
    rw [e]
    exact ⟨OnePoint.continuous_coe.comp_continuousOn an.continuousOn,
      fun t ht nt => congrArg ((↑) : ℂ → OnePoint ℂ) ((hi H).2 t ht nt)⟩
  · have e : T.componentSection hC i = (Rotate.Node.reciprocal ∘ hC.coord i) :=
      funext fun t => ite_eq_right H
    rw [e]
    refine ⟨Rotate.Node.reciprocal_continuous.comp_continuousOn an.continuousOn, ?_⟩
    intro t ht nt
    obtain ⟨d,eq⟩ := (ho H).2 t ht nt
    change Rotate.Node.reciprocal (hC.coord i t) = _
    rw [eq,Rotate.Node.reciprocal_of_ne (div_ne_zero (pow_ne_zero _ nt) (sub_ne_zero.mpr d)),inv_div]

theorem componentSection_separates (i j : J) (h : i ≠ j) :
    ∃ (C : Finset J) (hC : T.Active C), i ∈ C ∧ j ∈ C ∧
      T.componentSection hC i 0 ≠ T.componentSection hC j 0 := by
  obtain ⟨n,hn,neq,sim⟩ := T.first i j h
  let C := T.branch n i
  have hi : i ∈ C := T.own n i
  have hj : j ∈ C := T.branch_mem.mpr sim
  have card : 2 ≤ C.card :=
    Finset.one_lt_card.mpr ⟨i,hi,j,hj,h⟩
  have cs : T.Active C := ⟨card,n,hn,i,rfl⟩
  have hd : T.splitDepth C = n := by
    apply cs.splitDepth_eq_of_split (i := i) rfl
    intro e
    have m : j ∈ T.branch (n+1) i := by rwa [e]
    exact neq (T.branch_mem.mp m n (Nat.lt_succ_self _))
  refine ⟨C,cs,hi,hj,?_⟩
  rw [componentSection_central,componentSection_central,ite_eq_left hi,ite_eq_left hj,hd]
  exact fun eq => neq (OnePoint.coe_injective eq)

theorem finite_outgoing {P : Finset J} (hP : T.Active P) :
    Function.Injective (fun D : {D // T.Parent P D} => D.property.childCoeff) := by
  intro C D e
  apply Subtype.ext
  change C.property.childCoeff = D.property.childCoeff at e
  exact C.property.eq_filter.trans (by rw [e]; exact D.property.eq_filter.symm)

/-- Attachments on a component consist of distinct finite children and the
incoming point at infinity (when applicable). -/
def attachment {P : Finset J} (hP : T.Active P) (j : Option {D // T.Parent P D}) : OnePoint ℂ :=
  j.elim ∞ (fun D => ↑D.property.childCoeff)

theorem attachment_injective {P : Finset J} (hP : T.Active P) :
    Function.Injective (T.attachment hP) := by
  intro i j e
  cases i <;> cases j
  · rfl
  · exact (OnePoint.infty_ne_coe _ e).elim
  · exact (OnePoint.coe_ne_infty _ e).elim
  · exact congrArg some (T.finite_outgoing hP (OnePoint.coe_injective e))

end Components

section Edges
open scoped OnePoint
variable {J : Type} [Fintype J] {z : J → ℂ → ℂ} (T : ExpansionData z)

def edgeFiber {P C : Finset J} (e : T.Parent P C) (t : ℂ) :
    Set (OnePoint ℂ × OnePoint ℂ) :=
  Rotate.Node.fiber (e.offset t) (t ^ (T.splitDepth C - T.splitDepth P))

theorem edge_local {P C : Finset J} (e : T.Parent P C) (hC : T.Active C) (t u v : ℂ) :
    0 < T.splitDepth C - T.splitDepth P ∧
    IsOpenEmbedding (Rotate.Node.nodeChart (e.offset t)) ∧
    (Rotate.Node.nodeChart (e.offset t) (u,v) ∈ T.edgeFiber e t ↔
      u*v=t ^ (T.splitDepth C - T.splitDepth P)) :=
  ⟨e.edgeLength_pos hC, Rotate.Node.nodeChart_open _, Rotate.Node.mem_node_chart _ _ _ _⟩

theorem edge_central {P C : Finset J} (e : T.Parent P C) (hC : T.Active C)
    (v : OnePoint ℂ × OnePoint ℂ) :
    v ∈ T.edgeFiber e 0 ↔ v.1 = ↑e.childCoeff ∨ v.2 = ∞ := by
  rw [edgeFiber,zero_pow (e.edgeLength_pos hC).ne', e.offset_zero hC,
    Rotate.Node.mem_central]

def edge_smooth {P C : Finset J} (e : T.Parent P C) (hC : T.Active C)
    {t : ℂ} (nt : t ≠ 0) :
    OnePoint ℂ ≃ₜ T.edgeFiber e t :=
  Rotate.Node.smoothFiber (e.offset t) _ (pow_ne_zero _ nt)

theorem edge_mark_central {P C : Finset J} (e : T.Parent P C) (hC : T.Active C) (i : J) :
    (T.componentSection e.active i 0,T.componentSection hC i 0) ∈ T.edgeFiber e 0 ∧
    (T.componentSection e.active i 0,T.componentSection hC i 0) ≠
      ((↑e.childCoeff : OnePoint ℂ),∞) := by
  by_cases hi : i ∈ C
  · have hp := e.subset hi
    simp only [componentSection_central,ite_eq_left hi,ite_eq_left hp]
    refine ⟨(T.edge_central e hC _).mpr (Or.inl ?_),?_⟩
    · exact congrArg ((↑) : ℂ → OnePoint ℂ) (e.childCoeff_eq hi).symm
    · exact fun eq => OnePoint.coe_ne_infty _ (congrArg Prod.snd eq)
  · simp only [componentSection_central,ite_eq_right hi]
    refine ⟨(T.edge_central e hC _).mpr (Or.inr rfl),?_⟩
    intro eq
    have ex := congrArg Prod.fst eq
    by_cases hp : i ∈ P
    · rw [ite_eq_left hp] at ex
      exact hi (by rw [e.eq_filter]; exact Finset.mem_filter.mpr ⟨hp,OnePoint.coe_injective ex⟩)
    · rw [ite_eq_right hp] at ex
      exact OnePoint.infty_ne_coe _ ex

theorem edge_mark_disk :
    ∃ r : ℝ, 0 < r ∧ r ≤ T.radius ∧
      (∀ C (hC : T.Active C) i, ContinuousOn (T.componentSection hC i) (ball (0 : ℂ) r)) ∧
      ∀ P C (e : T.Parent P C) (hC : T.Active C) i t, t ∈ ball (0 : ℂ) r →
        (T.componentSection e.active i t,T.componentSection hC i t) ∈ T.edgeFiber e t ∧
        (T.componentSection e.active i t,T.componentSection hC i t) ≠
          ((↑(e.offset t) : OnePoint ℂ),∞) := by
  obtain ⟨r,hr,le,H⟩ := T.componentSection_disk
  refine ⟨r,hr,le,fun C hC i => (H C hC i).1,?_⟩
  intro P C e hC i t ht
  by_cases nt : t = 0
  · subst t
    simpa only [e.offset_zero hC] using! T.edge_mark_central e hC i
  rw [(H P e.active i).2 t ht nt,(H C hC i).2 t ht nt]
  refine ⟨(Rotate.Node.mem_finite _ _ _ _).mpr (e.affine hC nt (z i t)),?_⟩
  exact fun eq => OnePoint.coe_ne_infty _ (congrArg Prod.snd eq)

end Edges

section Paper
open scoped OnePoint
variable {J : Type} [Fintype J] {z v : J → ℂ → ℂ}
variable (T : ExpansionData z) (A : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card)
variable (L : Mark.FrameLaurent v)

/-- Finite local data for a single smooth parameter and the central stable
tree. All coordinates, charts, and frame orders refer to the same Taylor data. -/
structure StableLimit where
  radius : ℝ
  positive : 0 < radius
  withinTaylor : radius ≤ T.radius
  withinFrame : radius ≤ L.radius
  rooted : T.Active Finset.univ ∧ T.splitDepth Finset.univ = 0 ∧
    3 ≤ (T.children Finset.univ).card
  stable : ∀ C, T.Active C →
    3 ≤ (T.children C).card + (if C = Finset.univ then 0 else 1)
  reachesRoot : ∀ C, T.Active C → (T.parent^[T.splitDepth C]) C = Finset.univ
  section_cont : ∀ C (hC : T.Active C) i,
    ContinuousOn (T.componentSection hC i) (ball (0 : ℂ) radius)
  generic : ∀ C (hC : T.Active C) i t, t ∈ ball (0 : ℂ) radius → t ≠ 0 →
    T.componentSection hC i t = ↑((z i t-hC.center t)/t^T.splitDepth C)
  separates : ∀ i j : J, i ≠ j → ∃ (C : Finset J) (hC : T.Active C), i ∈ C ∧ j ∈ C ∧
    T.componentSection hC i 0 ≠ T.componentSection hC j 0
  nodes : ∀ P C (e : T.Parent P C) (hC : T.Active C) t u v,
    0 < T.splitDepth C - T.splitDepth P ∧
    IsOpenEmbedding (Rotate.Node.nodeChart (e.offset t)) ∧
    (Rotate.Node.nodeChart (e.offset t) (u,v) ∈ T.edgeFiber e t ↔
      u*v=t ^ (T.splitDepth C - T.splitDepth P))
  marks : ∀ P C (e : T.Parent P C) (hC : T.Active C) i t,
    t ∈ ball (0 : ℂ) radius →
      (T.componentSection e.active i t,T.componentSection hC i t) ∈ T.edgeFiber e t ∧
        (T.componentSection e.active i t,T.componentSection hC i t) ≠
          ((↑(e.offset t) : OnePoint ℂ),∞)
  frame : ∀ i, Mark.MeromorphicFrameRatio (T.terminalFrame A (v:=v) i) radius
    (L.exp i - (T.terminalDepth A i : ℤ)) (L.factor i)
  derivative : ∀ i t, t ∈ ball (0 : ℂ) radius → t ≠ 0 →
    HasDerivAt (fun u : ℂ => (z i t + u * v i t -
      (T.terminal_parent A i).active.center t) / t ^ T.terminalDepth A i)
      (T.terminalFrame A (v:=v) i t) 0

theorem stableLimit : Nonempty (T.StableLimit A L) := by
  obtain ⟨r,hr,tr,H⟩ := T.componentSection_disk
  obtain ⟨s,hs,ts,_,N⟩ := T.edge_mark_disk
  let d := min (min r s) L.radius
  have D : 0 < d := lt_min (lt_min hr hs) L.radius_pos
  have dr : d ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have ds : d ≤ s := (min_le_left _ _).trans (min_le_right _ _)
  have df : d ≤ L.radius := min_le_right _ _
  have subr : ball (0 : ℂ) d ⊆ ball 0 r := ball_subset_ball dr
  have subs : ball (0 : ℂ) d ⊆ ball 0 s := ball_subset_ball ds
  have subt : ball (0 : ℂ) d ⊆ ball 0 T.radius := ball_subset_ball (dr.trans tr)
  obtain ⟨R,R0,R3, _⟩ := T.stable_tree A
  refine ⟨⟨d,D,dr.trans tr,df,⟨R,R0,R3⟩,
    fun C hC => T.stable_valence A hC,fun C hC => hC.reaches_root,
    fun C hC i => ((H C hC i).1).mono subr,
    fun C hC i t ht nt => (H C hC i).2 t (subr ht) nt,
    T.componentSection_separates, fun _ _ e hC t u v => T.edge_local e hC t u v,
    fun P C e hC i t ht => N P C e hC i t (subs ht),
    fun i => (T.terminal_frames A L i).mono df,
    fun i t ht nt => (T.terminal_derivative A (v:=v) i (subt ht) nt).1⟩⟩

theorem root_section (t : ℂ) (ht : t ∈ ball (0 : ℂ) T.radius) (nt : t ≠ 0) (i : J) :
    T.componentSection (T.root_active A) i t = ↑(z i t) := by
  unfold componentSection
  rw [ite_eq_left (Finset.mem_univ _), (T.root_active A).coord_inside (Finset.mem_univ _) ht nt]
  have e : (T.root_active A).center t = 0 := by
    unfold Active.center
    rw [T.root_splitDepth A]
    simp [jet]
  rw [e,T.root_splitDepth A, sub_zero,pow_zero,div_one]

end Paper

end Cluster.ExpansionData

namespace SphericalChart.Sites
open Cluster
variable {m : ℕ} {B : ByLength m} (D : Sites B) (f : ℂ → B.Space)
variable (A : Gauged (fun i t => D.pos i (f t)))

theorem gauge_anchor_values :
    A.c ≠ 0 ∧ A.c ≠ 1 ∧ A.mark none 0 = 0 ∧
      A.mark (some 0) 0 = (-A.c)⁻¹ ∧ A.mark (some 1) 0 = (1-A.c)⁻¹ := by
  have p0 (t : ℂ) : D.pos 0 (f t) = 0 := (D.chart (f t)).1.property.2.1
  have p1 (t : ℂ) : D.pos 1 (f t) = 1 := (D.chart (f t)).1.property.2.2
  have p : ∀ᶠ t in 𝓝[≠] (0 : ℂ), (0:ℂ) ≠ A.c ∧ (1:ℂ) ≠ A.c ∧
      A.mark (some 0) t = (-A.c)⁻¹ ∧ A.mark (some 1) t = (1-A.c)⁻¹ :=
    A.formula.mono fun t q => by
      simpa only [p0,p1,mobius,zero_sub] using!
        And.intro (q 0).1 (And.intro (q 1).1 (And.intro (q 0).2 (q 1).2))
  have h (i : Option (Fin (D.n+2))) (a : ℂ)
      (e : ∀ᶠ t in 𝓝[≠] (0 : ℂ), A.mark i t = a) : A.mark i 0 = a := by
    apply tendsto_nhds_unique ((A.analytic i).continuousAt.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
    exact tendsto_const_nhds.congr' (e.mono fun _ q => q.symm)
  obtain ⟨t, q⟩ := p.exists
  refine ⟨q.1.symm,q.2.1.symm,by rw [A.infinity]; rfl,?_,?_⟩
  · exact h _ _ (p.mono fun _ q => q.2.2.1)
  · exact h _ _ (p.mono fun _ q => q.2.2.2)

theorem gauge_anchors (T : ExpansionData A.mark) :
    3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card := by
  obtain ⟨h0,h1,w0,w1,w2⟩ := gauge_anchor_values D f A
  rw [← T.constant_term none] at w0
  rw [← T.constant_term (some 0)] at w1
  rw [← T.constant_term (some 1)] at w2
  let S : Finset ℂ := {0,(-A.c)⁻¹,(1-A.c)⁻¹}
  have z1 : (-A.c)⁻¹ ≠ 0 := inv_ne_zero (neg_ne_zero.mpr h0)
  have z2 : (1-A.c)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr h1.symm)
  have e : (-A.c)⁻¹ ≠ (1-A.c)⁻¹ := by
    intro q
    have e := inv_injective q
    have f : (0:ℂ)=1 := by linear_combination e
    exact zero_ne_one f
  have card : S.card = 3 := by
    have ns : (0:ℂ) ∉ ({(-A.c)⁻¹,(1-A.c)⁻¹} : Finset ℂ) := by
      simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using! And.intro z1.symm z2.symm
    have nt : (-A.c)⁻¹ ∉ ({(1-A.c)⁻¹} : Finset ℂ) := by simpa only [Finset.mem_singleton] using! e
    change (insert 0 (insert ((-A.c)⁻¹) ({(1-A.c)⁻¹} : Finset ℂ))).card = 3
    rw [Finset.card_insert_of_notMem ns,Finset.card_insert_of_notMem nt,Finset.card_singleton]
  have sub : S ⊆ Finset.univ.image (fun i => T.coeff i 0) := by
    intro a ha
    simp only [S, Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with (rfl|rfl|rfl)
    · exact Finset.mem_image.mpr ⟨none,Finset.mem_univ _,w0⟩
    · exact Finset.mem_image.mpr ⟨some 0,Finset.mem_univ _,w1⟩
    · exact Finset.mem_image.mpr ⟨some 1,Finset.mem_univ _,w2⟩
  exact card ▸ Finset.card_le_card sub

theorem gauge_prepared (h : D.Clean f) :
    ∃ (A : Gauged (fun i t => D.pos i (f t))) (T : ExpansionData A.mark),
      ∃ L : Mark.FrameLaurent (A.moveFrame (fun i t => D.tangent i (f t))),
        3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card := by
  obtain ⟨A,⟨T⟩⟩ := projective_taylor _ h.1 (D.separated f)
  obtain ⟨L⟩ := Mark.frameLaurent_of_germs (A.frames_meromorphic _ h.2)
    (A.frames_nonzero _ (Eventually.of_forall fun t i => D.nonzero i (f t)))
  exact ⟨A,T,L,gauge_anchors D f A T⟩

end SphericalChart.Sites

end LeanK6.PeriodMaps.Sphere.Geo
