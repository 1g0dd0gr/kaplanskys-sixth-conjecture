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
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Tactic.Choose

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
variable {Γ X Y : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
    [ContinuousConstSMul Γ X] [T2Space X] [LocallyCompactSpace X]

def ProperOn (Γ X : Type) [Group Γ] [TopologicalSpace X] [MulAction Γ X] : Prop :=
  ∀ K : Set X, IsCompact K → {g : Γ | ∃ x ∈ K, g • x ∈ K}.Finite

def Transversal (Γ : Type) [Group Γ] {X : Type} [TopologicalSpace X] [MulAction Γ X]
    (S : Set X) : Prop :=
  ∃ K : Set X, IsCompact K ∧ K ⊆ S ∧ ∀ z ∈ S, ∃ g : Γ, g • z ∈ K

theorem ProperOn.eventually (pr : ProperOn Γ X) {C : Set X} (k : IsCompact C)
    (x : X) (A : Γ → X → Prop) (h : ∀ g : Γ, g • x ∈ C → ∀ᶠ y in 𝓝 x, A g y) :
    ∀ᶠ y in 𝓝 x, ∀ g : Γ, g • y ∈ C → A g y := by
  obtain ⟨V,v,n⟩ := exists_compact_mem_nhds x
  let G := {g : Γ | ∃ x ∈ V ∪ C, g • x ∈ V ∪ C}
  have a : ∀ᶠ y in 𝓝 x, ∀ g ∈ G, g • y ∈ C → A g y := by
    apply (pr _ (v.union k)).eventually_all.mpr
    intro g _
    by_cases e : g • x ∈ C
    · exact (h g e).mono fun _ r _ => r
    filter_upwards [((continuous_const_smul g).tendsto x).eventually
      (k.isClosed.isOpen_compl.mem_nhds e)] with y hy using fun r => False.elim (hy r)
  filter_upwards [a,n] with y hy hv g hg using
    hy g ⟨y,Or.inl hv,Or.inr hg⟩ hg

variable [MulAction Γ Y]

def pull (g : Γ) (f : X → Y) (x : X) : Y := g⁻¹ • f (g • x)

structure Invariant (Γ : Type) [Group Γ] {X Y : Type} [TopologicalSpace X]
    [MulAction Γ X] [MulAction Γ Y] (P : X → (X → Y) → Prop) : Prop where
  germ : ∀ x f h, f =ᶠ[𝓝 x] h → P x f → P x h
  move : ∀ (g : Γ) x f, P (g • x) f → P x (pull g f)

variable {P : X → (X → Y) → Prop} {S : Set X}

omit [T2Space X] in
theorem compact_witness (K : Set X) (k : IsCompact K)
    (h : ∀ x ∈ K, ∃ f, ∀ᶠ y in 𝓝 x, P y f) :
    ∃ (ι : Type) (_ : Fintype ι) (C : ι → Set X) (F : ι → X → Y),
      (∀ i, IsCompact (C i)) ∧ (∀ i x, x ∈ C i → ∀ᶠ y in 𝓝 x, P y (F i)) ∧
      ∀ x ∈ K, ∃ i, C i ∈ 𝓝 x := by
  classical
  have p (x : K) : ∃ (f : X → Y) (D : Set X), IsCompact D ∧ D ∈ 𝓝 x.val ∧
      ∀ u ∈ D, ∀ᶠ y in 𝓝 u, P y f := by
    obtain ⟨f,e⟩ := h _ x.property
    obtain ⟨D,n,m,c⟩ := LocallyCompactSpace.local_compact_nhds _ _ e.eventually_nhds
    exact ⟨f,D,c,n,fun u hu => m hu⟩
  choose f C c a l using p
  obtain ⟨s,hs⟩ := k.elim_finite_subcover (fun i => interior (C i)) (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (a ⟨x,hx⟩)⟩)
  refine ⟨↥s,inferInstance,fun i => C i,fun i => f i,fun _ => c _,fun i => l _,?_⟩
  intro x hx
  obtain ⟨i,hi,r⟩ := mem_iUnion₂.mp (hs hx)
  exact ⟨⟨i,hi⟩,mem_interior_iff_mem_nhds.mp r⟩


theorem Invariant.glue [Nonempty Y] (h : Invariant Γ P) (pr : ProperOn Γ X)
    (tr : Transversal Γ S) (exist : ∀ x ∈ S, ∃ f, ∀ᶠ y in 𝓝 x, P y f)
    (uniq : ∀ x ∈ S, ∀ f g, (∀ᶠ y in 𝓝 x, P y f) → (∀ᶠ y in 𝓝 x, P y g) →
      f =ᶠ[𝓝 x] g) :
    ∃ f, ∀ x ∈ S, ∀ᶠ y in 𝓝 x, P y f ∧ ∀ g : Γ, f (g • y) = g • f y := by
  classical
  obtain ⟨K,k,ks,rep⟩ := tr
  obtain ⟨ι,_,C,F,c,law,cov⟩ := compact_witness (P := P) _ k (fun x hx => exist _ (ks hx))
  have choose_one (y : X) : ∃ v : Y, (∃ (i : ι) (g : Γ), g • y ∈ C i) →
      ∃ (i : ι) (g : Γ), g • y ∈ C i ∧ v = pull g (F i) y := by
    by_cases e : ∃ (i : ι) (g : Γ), g • y ∈ C i
    · obtain ⟨i,g,m⟩ := e
      exact ⟨_,fun _ => ⟨i,g,m,rfl⟩⟩
    exact ⟨Classical.arbitrary Y,fun t => (e t).elim⟩
  choose f defn using choose_one
  refine ⟨f,fun x hx => ?_⟩
  obtain ⟨g,hg⟩ := rep x hx
  obtain ⟨i,hi⟩ := cov _ hg
  obtain ⟨a,ha⟩ := exist x hx
  have agree (i : ι) : ∀ᶠ y in 𝓝 x, ∀ u : Γ, u • y ∈ C i → pull u (F i) y = a y := by
    refine pr.eventually (c i) x _ (fun u hu => uniq x hx _ _ ?_ ha)
    filter_upwards [((continuous_const_smul u).tendsto x).eventually (law i _ hu)] with y hy
    exact h.move u y _ hy
  have v : ∀ᶠ y in 𝓝 x, ∀ k : Γ, f (k • y) = k • a y := by
    filter_upwards [eventually_all.mpr agree,((continuous_const_smul g).tendsto x).eventually hi]
      with y e m u
    obtain ⟨j,w,hw,t⟩ := defn (u • y)
      ⟨i,g*u⁻¹,by rw [mul_smul,inv_smul_smul];exact m⟩
    have r := e j (w*u) (by rwa [mul_smul])
    rw [t, ← r]
    simp only [pull,mul_smul,mul_inv_rev,smul_inv_smul]
  have ae : a =ᶠ[𝓝 x] f := v.mono fun y hy => by simpa using (hy 1).symm
  filter_upwards [ha,ae.eventually_nhds,v] with y p eq hy
  exact ⟨h.germ y a f eq p,fun u => by rw [hy u,eq.self_of_nhds]⟩

end Tilt
end SphereIntegrality
end
