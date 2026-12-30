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
public import LeanK6.SphereIntegrality.NormDeformations.Saturate
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith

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

theorem by_radius {R : ℝ} (pos : 0 ≤ R) (P : ℝ → Prop)
    (down : ∀ a b, a ≤ b → P b → P a)
    (limit : ∀ s, 0 ≤ s → s ≤ R → (∀ t, t < s → P t) → P s)
    (start : P 0) (step : ∀ s, 0 ≤ s → s < R → P s → ∃ t, s < t ∧ P t) : P R := by
  let A := {s | s ≤ R ∧ P s}
  have z : (0:ℝ) ∈ A := ⟨pos,start⟩
  have bd : BddAbove A := ⟨R,fun _ h => h.1⟩
  have ne : A.Nonempty := ⟨0,z⟩
  let s := sSup A
  have s₀ : 0 ≤ s := le_csSup bd z
  have e : s ≤ R := csSup_le ne (fun _ h => h.1)
  have h : P s := by
    apply limit s s₀ e
    intro t lt
    obtain ⟨b,hb,r⟩ := exists_lt_of_lt_csSup ne lt
    exact down t b r.le hb.2
  rcases e.eq_or_lt with eq|lt
  · rwa [← eq]
  obtain ⟨t,r,k⟩ := step s s₀ lt h
  have m : min t R ∈ A := ⟨min_le_right _ _,down _ _ (min_le_left t R) k⟩
  exact False.elim ((lt_min r lt).not_ge (le_csSup bd m))

variable {Γ X Y : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
    [ContinuousConstSMul Γ X] [T2Space X] [LocallyCompactSpace X] [MulAction Γ Y]

structure Height (Γ : Type) [Group Γ] (X : Type) [TopologicalSpace X] [MulAction Γ X] where
  d : X → ℝ
  cont : Continuous d
  nonneg : ∀ x, 0 ≤ d x
  inv : ∀ (g : Γ) x, d (g • x) = d x
  compact : ∀ r, Transversal Γ {x | d x ≤ r}
  proper : ProperOn Γ X

namespace Height
variable {H : Height Γ X} {P : X → (X → Y) → Prop} {r R : ℝ} {f g : X → Y}

omit [ContinuousConstSMul Γ X] [T2Space X] [LocallyCompactSpace X] in
theorem wider (H : Height Γ X) (r : ℝ) (B : X → Prop)
    (ne : ∀ x, H.d x ≤ r → ∀ᶠ y in 𝓝 x, B y)
    (carry : ∀ x, (∀ᶠ y in 𝓝 x, B y) → ∀ u : Γ, B (u • x)) :
    ∃ t, r < t ∧ ∀ x, H.d x < t → B x := by
  obtain ⟨K,k,_,rep⟩ := H.compact (r+1)
  let S := {x | B x}
  let A := K ∩ (interior S)ᶜ
  have q : ∃ t, r < t ∧ t ≤ r+1 ∧ ∀ y ∈ A, t ≤ H.d y := by
    rcases A.eq_empty_or_nonempty with h|h
    · exact ⟨_,lt_add_one _,le_rfl,by rw [h]; simp⟩
    obtain ⟨x,hx,m⟩ := (k.inter_right (isOpen_interior (s := S)).isClosed_compl).exists_isMinOn
      h H.cont.continuousOn
    have lt : r < H.d x := lt_of_not_ge fun l => hx.2 (mem_interior_iff_mem_nhds.mpr (ne x l))
    exact ⟨_,lt_min lt (lt_add_one _),min_le_right _ _,fun _ hy => (min_le_left _ _).trans (m hy)⟩
  obtain ⟨t,tr,ts,m⟩ := q
  refine ⟨t,tr,fun x hx => ?_⟩
  obtain ⟨u,hu⟩ := rep x (hx.le.trans ts)
  have a : u • x ∈ interior S := by
    by_contra no
    have e := m _ ⟨hu,no⟩
    rw [H.inv] at e
    exact hx.not_ge e
  simpa using carry _ (mem_interior_iff_mem_nhds.mp a) u⁻¹

def Solves (H : Height Γ X) (P : X → (X → Y) → Prop) (s : ℝ) (f : X → Y) : Prop :=
  ∀ x, H.d x < s → P x f ∧ ∀ g : Γ, f (g • x) = g • f x

def Patch (H : Height Γ X) (P : X → (X → Y) → Prop) (s : ℝ) (f : X → Y)
    (x : X) (g : X → Y) : Prop := ∀ᶠ y in 𝓝 x, P y g ∧ (H.d y < s → g y = f y)

def Unique (H : Height Γ X) (P : X → (X → Y) → Prop) (R : ℝ) : Prop :=
  ∀ r, 0 ≤ r → r < R → ∀ f, H.Solves P r f → ∀ x, H.d x = r →
    ∀ g h, H.Patch P r f x g → H.Patch P r f x h → g =ᶠ[𝓝 x] h

def Continues (H : Height Γ X) (P : X → (X → Y) → Prop) (R : ℝ) : Prop :=
  ∀ r, 0 ≤ r → r < R → ∀ f, H.Solves P r f → ∀ x, H.d x = r →
    ∃ g, H.Patch P r f x g

omit [ContinuousConstSMul Γ X] [LocallyCompactSpace X] [T2Space X] in
theorem Solves.shrink (h : H.Solves P R f) (e : r ≤ R) : H.Solves P r f :=
  fun x l => h x (l.trans_le e)

omit [ContinuousConstSMul Γ X] [LocallyCompactSpace X] [T2Space X] in
theorem Unique.eq {s : ℝ} (a : H.Unique P R) (p : 0 ≤ s) (e : s ≤ R)
    (h : H.Solves P s f) (k : H.Solves P s g) :
    ∀ x, H.d x < s → f x = g x := by
  apply by_radius p (fun t => ∀ x, H.d x < t → f x = g x)
  · exact fun _ _ le u x hx => u x (hx.trans_le le)
  · intro t _ _ b x hx
    obtain ⟨w,l,z⟩ := exists_between hx
    exact b w z x l
  · exact fun x hx => False.elim ((H.nonneg x).not_gt hx)
  intro t t₀ ts b
  have v : ∀ x, H.d x ≤ t → ∀ᶠ y in 𝓝 x, H.d y < s ∧ f y = g y := by
    intro x hx
    have n : ∀ᶠ y in 𝓝 x, H.d y < s := (H.cont.tendsto x).eventually (gt_mem_nhds (hx.trans_lt ts))
    apply n.and
    rcases hx.eq_or_lt with eq|l
    · refine a t t₀ (ts.trans_le e) f (h.shrink ts.le) x eq f g ?_ ?_
      · exact n.mono fun y hy => ⟨(h y hy).1,fun _ => rfl⟩
      exact n.mono fun y hy => ⟨(k y hy).1,fun m => (b y m).symm⟩
    exact ((H.cont.tendsto x).eventually (gt_mem_nhds l)).mono fun y hy => b y hy
  obtain ⟨u,tu,r⟩ := H.wider t _ v (by
    intro x hx g'
    obtain ⟨m,d⟩ := hx.self_of_nhds
    exact ⟨by rwa [H.inv], by rw [(h x m).2,(k x m).2,d]⟩)
  exact ⟨u,tu,fun x hx => (r x hx).2⟩


theorem extend [Nonempty Y] (inv : Invariant Γ P) (u : H.Unique P R) (a : H.Continues P R)
    (r₀ : 0 ≤ r) (l : r < R) (sol : H.Solves P r f) :
    ∃ t, r < t ∧ ∃ h, H.Solves P t h := by
  let S := {x | H.d x ≤ r}
  let B := fun x g => P x g ∧ (H.d x < r → g x = f x)
  have b : Invariant Γ B := by
    constructor
    · intro x g h e t
      exact ⟨inv.germ _ _ _ e t.1,fun m => e.self_of_nhds.symm.trans (t.2 m)⟩
    · intro w x g t
      refine ⟨inv.move w x _ t.1,fun m => ?_⟩
      rw [pull,t.2 (by rwa [H.inv]),(sol x m).2,inv_smul_smul]
  have ex (x) (hx : x ∈ S) : ∃ g, ∀ᶠ y in 𝓝 x, B y g := by
    rcases (show H.d x ≤ r from hx).eq_or_lt with e|e
    · exact a r r₀ l f sol x e
    exact ⟨f,((H.cont.tendsto x).eventually (gt_mem_nhds e)).mono
      fun y h => ⟨(sol y h).1,fun _ => rfl⟩⟩
  have un (x) (hx : x ∈ S) (g h : X → Y) (e : H.Patch P r f x g) (k : H.Patch P r f x h) :
      g =ᶠ[𝓝 x] h := by
    rcases (show H.d x ≤ r from hx).eq_or_lt with t|t
    · exact u r r₀ l f sol x t g h e k
    filter_upwards [e,k,(H.cont.tendsto x).eventually (gt_mem_nhds t)] with y eg eh z
      using (eg.2 z).trans (eh.2 z).symm
  obtain ⟨g,ok⟩ := b.glue H.proper (H.compact r) ex un
  obtain ⟨v,vr,hv⟩ := H.wider r _ ok (by
    intro x hx t
    obtain ⟨xok,m⟩ := hx.self_of_nhds
    have y : B (t • x) (pull t⁻¹ g) := b.move t⁻¹ _ _ (by rwa [inv_smul_smul])
    have e : pull t⁻¹ g =ᶠ[𝓝 (t • x)] g := by
      have c := (continuous_const_smul t⁻¹).tendsto (t • x)
      rw [inv_smul_smul] at c
      filter_upwards [c.eventually hx] with z hz
      simp only [pull,inv_inv,← hz.2 t,smul_inv_smul]
    refine ⟨b.germ _ _ _ e y,fun k => ?_⟩
    rw [← mul_smul,m,m,mul_smul])
  exact ⟨v,vr,g,fun x hx => ⟨(hv x hx).1.1,(hv x hx).2⟩⟩

omit [ContinuousConstSMul Γ X] [LocallyCompactSpace X] [T2Space X] in
theorem limit [Nonempty Y] (inv : Invariant Γ P) (u : H.Unique P R) (e : r ≤ R)
    (exist : ∀ t, t < r → ∃ f, H.Solves P t f) : ∃ f, H.Solves P r f := by
  classical
  have inner (x : X) (hx : H.d x < r) :
      ∃ (t : ℝ) (f : X → Y), H.d x < t ∧ t < r ∧ H.Solves P t f := by
    obtain ⟨t,l,k⟩ := exists_between hx
    obtain ⟨f,h⟩ := exist t k
    exact ⟨t,f,l,k,h⟩
  choose! t g law using inner
  let F := fun x => g x x
  have same (s : ℝ) (k : s < r) (f : X → Y) (h : H.Solves P s f)
      (y : X) (hy : H.d y < s) : f y = F y := by
    obtain ⟨yt,ty,b⟩ := law y (hy.trans k)
    have i := lt_min hy yt
    exact u.eq ((H.nonneg y).trans i.le) ((min_le_left _ _).trans (k.le.trans e))
      (h.shrink (min_le_left _ _)) (b.shrink (min_le_right _ _)) y i
  refine ⟨F,fun x hx => ?_⟩
  obtain ⟨x₀,s₀,h⟩ := law x hx
  obtain ⟨p,k⟩ := h x x₀
  constructor
  · exact inv.germ x _ _ (((H.cont.tendsto x).eventually (gt_mem_nhds x₀)).mono
      (fun y hy => same _ s₀ _ h y hy)) p
  intro a
  rw [← same _ s₀ _ h (a • x) (by rwa [H.inv]),k]
 
theorem solve [Nonempty Y] (inv : Invariant Γ P) (u : H.Unique P R) (a : H.Continues P R)
    (hr : 0 ≤ R) : ∃ f, H.Solves P R f := by
  refine by_radius hr (fun t => ∃ f, H.Solves P t f) ?_ ?_ ?_ ?_
  · rintro _ _ le ⟨f,h⟩
    exact ⟨f,h.shrink le⟩
  · exact fun _ _ e => limit inv u e
  · exact ⟨fun _ => Classical.arbitrary Y,fun x hx => False.elim ((H.nonneg x).not_gt hx)⟩
  · rintro t t₀ e ⟨f,h⟩
    exact extend inv u a t₀ e h

end Height

end Tilt
end SphereIntegrality
end
