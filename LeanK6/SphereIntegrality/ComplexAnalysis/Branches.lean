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
public import LeanK6.SphereIntegrality.ComplexAnalysis.Sheets
public import LeanK6.SphereIntegrality.ComplexAnalysis.HolCalculus
public import Mathlib.Analysis.Convex.PathConnected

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
open Metric Set Module
open scoped Classical ContDiff
namespace ComplexAnalysis
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
variable {S : E → Finset F} {x : E} {U : Set E}

omit [NormedSpace ℂ E] [NormedSpace ℂ F] in
theorem enum_near {g : ↥(S x) → E → F} (k : ∀ i, Tendsto (g i) (𝓝 x) (𝓝 i.val))
    (l : ∀ i, ∀ᶠ y in 𝓝 x, g i y ∈ S y) (m : ∀ᶠ y in 𝓝 x, (S y).card = (S x).card) :
    ∀ᶠ y in 𝓝 x, ∀ w, w ∈ S y ↔ ∃ i, g i y = w := by
  have t : ∀ᶠ y in 𝓝 x, ∀ i j, g i y = g j y → i = j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : i = j
    · exact .of_forall fun _ _ => h
    exact (separated (k i) (k j) (fun e => h (Subtype.ext e))).mono fun _ d e => (d e).elim
  filter_upwards [t,eventually_all.mpr l,m] with y a b e w
  let r : ↥(S x) → ↥(S y) := fun i => ⟨g i y,b i⟩
  have p : Function.Bijective r := (Fintype.bijective_iff_injective_and_card r).mpr
    ⟨fun i j h => a i j (congrArg Subtype.val h),by rw [Fintype.card_coe,Fintype.card_coe,e]⟩
  constructor
  · intro v
    obtain ⟨i,rh⟩ := p.2 ⟨w,v⟩
    exact ⟨i,congrArg Subtype.val rh⟩
  rintro ⟨i,rfl⟩
  exact b i

def Branches (S : E → Finset F) (x : E) :=
  ∃ g : ↥(S x) → E → F, (∀ i, Hol (g i) x ∧ g i x = i.val) ∧
    ∀ᶠ y in 𝓝 x, ∀ w, w ∈ S y ↔ ∃ i, g i y = w

namespace Branches

theorem mk (k : ∀ i : ↥(S x), ∃ g : E → F, Hol g x ∧ g x = i.val ∧
    ∀ᶠ y in 𝓝 x, g y ∈ S y) (l : ∀ᶠ y in 𝓝 x, (S y).card = (S x).card) : Branches S x := by
  choose g a b m using k
  exact ⟨g,fun i => ⟨a i,b i⟩,enum_near (g := g) (fun i => (b i) ▸ (a i).cont.tendsto) m l⟩

theorem split (h : Branches S x) : Split S x := by
  obtain ⟨g,k,l⟩ := h
  exact ⟨g,fun i => (k i).2 ▸ (k i).1.cont.tendsto,l⟩

theorem comp {p : G → E} {z : G} (h : Branches S (p z)) (k : Hol p z) : Branches (S ∘ p) z := by
  obtain ⟨g,a,b⟩ := h
  exact ⟨fun i => g i ∘ p,fun i => ⟨(a i).1.comp k,(a i).2⟩,k.cont.eventually b⟩

theorem hol {f : E → F} (h : Branches S x) (k : ContinuousAt f x)
    (l : ∀ᶠ y in 𝓝 x, f y ∈ S y) : Hol f x := by
  obtain ⟨g,a,b⟩ := h
  let i : ↥(S x) := ⟨f x,l.self_of_nhds⟩
  apply (a i).1.congr
  exact (follow (fun j => (a j).2 ▸ (a j).1.cont.tendsto) b i tendsto_id k l).mono
    fun _ e => e.symm

theorem label_on (h : ∀ y ∈ U, Branches S y) (o : IsOpen U) (k : Convex ℝ U) (a : x ∈ U) :
    ∃ g : ↥(S x) → E → F, Labelling S U _ g ∧ (∀ i, g i x = i.val) ∧
      (∀ i, ∀ y ∈ U, Hol (g i) y) := by
  let := k.contractibleSpace ⟨_,a⟩
  let := o.locallyPathConnectedSpace
  obtain ⟨g,l,q⟩ := label (fun y m => (h y m).split) a
  exact ⟨g,l,q,fun i y m => (h y m).hol ((l.cont i).continuousAt (o.mem_nhds m))
    ((o.eventually_mem m).mono fun _ t => l.has i t)⟩

theorem eqOn {f g : E → F} (h : ∀ y ∈ U, Branches S y) (k : IsPreconnected U)
    (p : ContinuousOn f U) (q : ContinuousOn g U) (a : ∀ y ∈ U, f y ∈ S y)
    (b : ∀ y ∈ U, g y ∈ S y) (m : x ∈ U) (e : f x = g x) : EqOn f g U := by
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp k
  have r := section_eq (S := S ∘ (Subtype.val : U → E))
    (fun y => (h _ y.property).split.comp continuous_subtypeVal.continuousAt)
    (continuousOn_iff_continuous_domRestrict.mp p) (continuousOn_iff_continuous_domRestrict.mp q)
    (fun y => a _ y.property) (fun y => b _ y.property)
    (x := ⟨x,m⟩) e
  exact fun y t => congrFun r ⟨y,t⟩

end Branches
end ComplexAnalysis

end Tilt
end SphereIntegrality
end
