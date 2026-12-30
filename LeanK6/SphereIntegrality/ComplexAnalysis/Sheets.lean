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
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open Set
open scoped Classical
namespace ComplexAnalysis
variable {X Y V : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace V]
    {S : X → Finset V} {x : X}

def Split (S : X → Finset V) (x : X) :=
  ∃ g : ↥(S x) → X → V, (∀ i, Tendsto (g i) (𝓝 x) (𝓝 i.val)) ∧
    ∀ᶠ y in 𝓝 x, ∀ w, w ∈ S y ↔ ∃ i, g i y = w

theorem Split.comp {a : Y → X} {y : Y} (h : Split S (a y)) (c : ContinuousAt a y) :
    Split (S ∘ a) y := by
  obtain ⟨g,k,l⟩ := h
  exact ⟨fun i => g i ∘ a,fun i => (k i).comp c,c.eventually l⟩

theorem separated [T2Space V] {J : Type} {l : Filter J} {g f : J → V} {u v : V}
    (a : Tendsto f l (𝓝 u)) (b : Tendsto g l (𝓝 v)) (d : u ≠ v) :
    ∀ᶠ j in l, f j ≠ g j :=
  (a.prodMk_nhds b).eventually (isClosed_diagonal.isOpen_compl.eventually_mem d)

theorem follow [T2Space V] {g : ↥(S x) → X → V}
    (k : ∀ i, Tendsto (g i) (𝓝 x) (𝓝 i.val))
    (r : ∀ᶠ y in 𝓝 x, ∀ w, w ∈ S y ↔ ∃ i, g i y = w)
    {J : Type} {l : Filter J} {u : J → X} {v : J → V} (i : ↥(S x))
    (c : Tendsto u l (𝓝 x)) (d : Tendsto v l (𝓝 i.val))
    (m : ∀ᶠ j in l, v j ∈ S (u j)) : ∀ᶠ j in l, v j = g i (u j) := by
  have e : ∀ᶠ j in l, ∀ t, t ≠ i → g t (u j) ≠ v j := by
    apply eventually_all.mpr
    intro t
    by_cases a : t = i
    · exact .of_forall fun _ b => (b a).elim
    exact (separated ((k t).comp c) d (fun h => a (Subtype.ext h))).mono fun _ n _ => n
  filter_upwards [e,c.eventually r,m] with j a b z
  obtain ⟨t,q⟩ := (b _).mp z
  exact (by_contra fun h => a t (by rintro rfl; exact h q.symm) q)

abbrev Sheets (S : X → Finset V) := {p : X × V // p.2 ∈ S p.1}

def sheetProj (S : X → Finset V) (q : Sheets S) : X := q.val.1

theorem sheet_open (h : ∀ x, Split S x) : IsOpenMap (sheetProj S) := by
  intro U u
  obtain ⟨W,w,rfl⟩ := isOpen_induced_iff.mp u
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨⟨⟨x,v⟩,a⟩,b,rfl⟩
  obtain ⟨g,k,l⟩ := h x
  let i : ↥(S x) := ⟨v,a⟩
  have c : Tendsto (fun y => (y,g i y)) (𝓝 x) (𝓝 (x,v)) :=
    tendsto_id.prodMk_nhds (k i)
  filter_upwards [l,c.eventually (w.eventually_mem (show (x,v) ∈ W from b))] with y t d
  exact ⟨⟨(y,g i y),(t _).mpr ⟨i,rfl⟩⟩,d,rfl⟩

theorem sheet_closed (h : ∀ x, Split S x) : IsClosedMap (sheetProj S) := by
  intro U u
  obtain ⟨W,w,e⟩ := isOpen_induced_iff.mp u.isOpen_compl
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x a
  obtain ⟨g,k,l⟩ := h x
  have r : ∀ᶠ y in 𝓝 x, ∀ i, (y,g i y) ∈ W := by
    apply eventually_all.mpr
    intro i
    have d : (x,i.val) ∈ W := by
      change (⟨(x,i.val),i.property⟩ : Sheets S) ∈ Subtype.val ⁻¹' W
      rw [e]
      exact fun m => a ⟨_,m,rfl⟩
    exact (tendsto_id.prodMk_nhds (k i)).eventually (w.eventually_mem d)
  filter_upwards [r,l] with y c d
  rintro ⟨⟨⟨z,v⟩,m⟩,q,rfl⟩
  obtain ⟨i,r⟩ := (d v).mp m
  change g i z = v at r
  subst v
  exact (show (⟨(z,g i z),m⟩ : Sheets S) ∈ Uᶜ by rw [← e]; exact c i) q

theorem sheet_cover [T2Space X] [T2Space V] (h : ∀ x, Split S x) :
    IsCoveringMapOn (sheetProj S) univ := by
  apply (sheet_closed h).isCoveringMapOn_of_isLocalHomeomorphOn
  · intro x _
    have a : (fun p : Sheets S => p.val.2) '' (sheetProj S ⁻¹' {x}) ⊆ (S x : Set V) := by
      rintro _ ⟨⟨⟨y,v⟩,m⟩,e,rfl⟩
      change y = x at e
      subst y
      exact m
    refine ((S x).finite_toSet.subset a).of_finite_image ?_
    intro p hp q hq ht
    exact Subtype.ext (Prod.ext ((show sheetProj S p = x from hp).trans
      (show sheetProj S q = x from hq).symm) ht)
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  rintro ⟨⟨x,v⟩,m⟩ _
  obtain ⟨g,k,l⟩ := h x
  let i : ↥(S x) := ⟨v,m⟩
  let U := {p : Sheets S | p.val.2 = g i p.val.1}
  have c : Continuous (sheetProj S) := continuous_subtypeVal.fst
  have a : Continuous (fun p : Sheets S => p.val.2) := continuous_subtypeVal.snd
  have t : U ∈ 𝓝 (⟨(x,v),m⟩ : Sheets S) :=
    follow k l i (u := sheetProj S) (v := fun p => p.val.2)
      (c.tendsto _) (a.tendsto _) (.of_forall fun p => p.property)
  refine ⟨interior U,interior_mem_nhds.mpr t,
    isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨c.comp continuous_subtypeVal,?_,(sheet_open h).comp isOpen_interior.isOpenMap_subtypeVal⟩⟩
  intro p q e
  apply Subtype.ext
  exact Subtype.ext (Prod.ext e ((show p.val.val.2 = g i (sheetProj S p.val) from
    interior_subset p.property).trans ((congrArg (g i) e).trans
      (show q.val.val.2 = g i (sheetProj S q.val) from interior_subset q.property).symm)))

theorem Split.eq [T2Space V] (h : Split S x) {a b : X → V}
    (k : ContinuousAt a x) (l : ContinuousAt b x) (p : ∀ᶠ y in 𝓝 x, a y ∈ S y)
    (q : ∀ᶠ y in 𝓝 x, b y ∈ S y) (r : a x = b x) : a =ᶠ[𝓝 x] b := by
  obtain ⟨g,c,d⟩ := h
  let i : ↥(S x) := ⟨a x,p.self_of_nhds⟩
  have v : Tendsto b (𝓝 x) (𝓝 i.val) := by change Tendsto b _ (𝓝 (a x)); rw [r]; exact l
  filter_upwards [follow c d i tendsto_id k p,follow c d i tendsto_id v q] with _ e u
  exact e.trans u.symm

theorem section_eq [PreconnectedSpace X] [T2Space V] (h : ∀ x, Split S x)
    {a b : X → V} (k : Continuous a) (l : Continuous b) (p : ∀ y, a y ∈ S y)
    (q : ∀ y, b y ∈ S y) (r : a x = b x) : a = b := by
  have e : IsClopen {y | a y = b y} :=
    ⟨isClosed_eq k l,isOpen_iff_mem_nhds.mpr fun y t =>
      (h y).eq k.continuousAt l.continuousAt (.of_forall p) (.of_forall q) t⟩
  exact funext fun y => isPreconnected_univ.subset_isClopen e
    ⟨x,mem_univ _,r⟩ (mem_univ y)

theorem sheets_exist [T2Space X] [T2Space V] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (h : ∀ x, Split S x) (x : X) (i : ↥(S x)) :
    ∃ v : X → V, Continuous v ∧ (∀ y, v y ∈ S y) ∧ v x = i.val := by
  let p : Sheets S := ⟨(x,i.val),i.property⟩
  obtain ⟨f,⟨e,m⟩,_⟩ := (sheet_cover h).existsUnique_continuousMap_lifts (ContinuousMap.id X)
    (a₀ := x) (e₀ := p) rfl (fun _ => mem_univ _)
  refine ⟨fun y => (f y).val.2,(continuous_subtypeVal.comp f.continuous).snd,?_,congrArg (fun p : Sheets S => p.val.2) e⟩
  intro y
  have t := (f y).property
  change (f y).val.2 ∈ S ((sheetProj S ∘ f) y) at t
  rw [m] at t
  exact t

structure Labelling (S : X → Finset V) (U : Set X) (ι : Type) (g : ι → X → V) : Prop where
  cont : ∀ i, ContinuousOn (g i) U
  inj : ∀ y ∈ U, Function.Injective (fun i => g i y)
  mem : ∀ y ∈ U, ∀ w, w ∈ S y ↔ ∃ i, g i y = w

theorem Labelling.has {U : Set X} {ι : Type} {g : ι → X → V}
    (h : Labelling S U ι g) (i : ι) {y : X} (m : y ∈ U) : g i y ∈ S y :=
  (h.mem y m _).mpr ⟨i,rfl⟩

theorem label [T2Space X] [T2Space V] {U : Set X} [SimplyConnectedSpace U]
    [LocallyPathConnectedSpace U] (h : ∀ y ∈ U, Split S y) (a : x ∈ U) :
    ∃ g : ↥(S x) → X → V, Labelling S U _ g ∧ ∀ i, g i x = i.val := by
  let z : U := ⟨x,a⟩
  let T := S ∘ (Subtype.val : U → X)
  have k : ∀ w, Split T w := fun w => (h _ w.property).comp continuous_subtypeVal.continuousAt
  choose f c l e using sheets_exist k z
  let g := fun (i : ↥(S x)) (y : X) => if b : y ∈ U then f i ⟨y,b⟩ else i.val
  have q (i) (w : U) : g i w.val = f i w := dite_eq_left w.property
  refine ⟨g,⟨?_,?_,?_⟩,fun i => (q i z).trans (e i)⟩
  · intro i
    rw [continuousOn_iff_continuous_domRestrict,show U.domRestrict (g i) = f i from funext (q i)]
    exact c i
  · intro y m i j s
    let w : U := ⟨y,m⟩
    have d := section_eq k (c i) (c j) (l i) (l j) ((q i w).symm.trans (s.trans (q j w)))
    exact Subtype.ext ((e i).symm.trans ((congrFun d z).trans (e j)))
  intro y m v
  let w : U := ⟨y,m⟩
  constructor
  · intro t
    obtain ⟨F,C,L,E⟩ := sheets_exist k w ⟨v,t⟩
    let i : ↥(S x) := ⟨F z,L z⟩
    have d := section_eq k (c i) C (l i) L (show f i z = F z from e i)
    exact ⟨i,(q i w).trans ((congrFun d w).trans E)⟩
  rintro ⟨i,rfl⟩
  rw [show g i y = _ from q i w]
  exact l i w

end ComplexAnalysis

end Tilt
end SphereIntegrality
end
