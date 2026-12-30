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

public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Connected.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Locally constant functions extend uniquely across a filling whose
small punctured neighborhoods are nonempty and preconnected. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open Set Topology Filter
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false

variable {X A : Type*} [TopologicalSpace X]

def Filling (D : Set X) : Prop :=
  ∀ (O : Set X), IsOpen O → ∀ x ∈ O,
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧ (V ∩ D).Nonempty ∧ IsPreconnected (V ∩ D)

namespace Filling
variable {D O : Set X} (h : Filling D)

include h in
theorem dense : Dense D := by
  rw [dense_iff_inter_open]
  intro U o n
  obtain ⟨x,hx⟩ := n
  obtain ⟨V,_,_,sub,⟨y,hy⟩,_⟩ := h U o x hx
  exact ⟨y,sub hy.1,hy.2⟩

include h in
theorem pull_open (op : IsOpen O) : Filling (Subtype.val ⁻¹' D : Set O) := by
  intro U u x hx
  obtain ⟨V,v,hx',le,non,conn⟩ :=
    h (Subtype.val '' U) (op.isOpenMap_subtype_val U u) x.val ⟨x,hx,rfl⟩
  let W : Set O := Subtype.val ⁻¹' V
  have e : Subtype.val '' (W ∩ (Subtype.val ⁻¹' D : Set O)) = V ∩ D := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hz
      obtain ⟨y,hy,rfl⟩ := le hz.1
      exact ⟨y,hz,rfl⟩
  refine ⟨W,v.preimage continuous_subtype_val,hx',?_,?_ ,?_⟩
  · intro y hy
    obtain ⟨z,hz,e⟩ := le hy
    exact (Subtype.ext e : z=y) ▸ hz
  · rw [←e] at non
    exact image_nonempty.mp non
  · apply IsInducing.subtypeVal.isPreconnected_image.mp
    simpa only [e] using conn

def restrict (D : Set X) (f : LocallyConstant X A) : LocallyConstant D A :=
  LocallyConstant.comap ⟨Subtype.val,continuous_subtype_val⟩ f

include h in
theorem restrict_injective : Function.Injective (restrict D : LocallyConstant X A → _) := by
  intro f g e
  apply LocallyConstant.ext
  intro x
  obtain ⟨U,u,hx,p⟩ := f.isLocallyConstant.exists_open x
  obtain ⟨V,v,hx',q⟩ := g.isLocallyConstant.exists_open x
  obtain ⟨z,hz⟩ := h.dense.inter_open_nonempty _ (u.inter v) ⟨x,hx,hx'⟩
  have t : f z = g z := congrArg (fun F : LocallyConstant D A => F ⟨z,hz.2⟩) e
  exact (p z hz.1.1).symm.trans (t.trans (q z hz.1.2))

theorem lc_on_inter (f : LocallyConstant D A) {V : Set X} (c : IsPreconnected (V ∩ D))
    {x y : D} (hx : x.val ∈ V) (hy : y.val ∈ V) : f x = f y := by
  have e : Subtype.val '' (Subtype.val ⁻¹' V : Set D) = V ∩ D := by
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨ht,t.property⟩
    · intro hz
      exact ⟨⟨z,hz.2⟩,hz.1,rfl⟩
  apply f.apply_eq_of_isPreconnected (s:=(Subtype.val ⁻¹' V : Set D)) ?_ hx hy
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  rwa [e]

include h in
theorem extend_exists (f : LocallyConstant D A) :
    ∃ g : LocallyConstant X A, restrict D g = f := by
  classical
  choose V op hx sub n c using fun x => h univ isOpen_univ x trivial
  choose y hy using n
  let g (x : X) : A := f ⟨y x,(hy x).2⟩
  have loc (x : X) (z : D) (hz : z.val ∈ V x) : g x = f z :=
    lc_on_inter f (c x) (hy x).1 hz
  have cg : IsLocallyConstant g := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro x
    refine ⟨V x,op x,hx x,fun z hz => ?_⟩
    obtain ⟨w,hw⟩ := h.dense.inter_open_nonempty _ ((op x).inter (op z)) ⟨z,hz,hx z⟩
    exact (loc z ⟨w,hw.2⟩ hw.1.2).trans (loc x ⟨w,hw.2⟩ hw.1.1).symm
  exact ⟨⟨g,cg⟩,LocallyConstant.ext fun z => loc z.val z (hx z.val)⟩

def equiv : LocallyConstant X A ≃ LocallyConstant D A :=
  Equiv.ofBijective (restrict D) ⟨h.restrict_injective,h.extend_exists⟩

def extend (f : LocallyConstant D A) : LocallyConstant X A := h.equiv.symm f

@[simp] theorem restrict_extend (f : LocallyConstant D A) :
    restrict D (h.extend f) = f := h.equiv.apply_symm_apply f

@[simp] theorem extend_val (f : LocallyConstant D A) (x : D) :
    h.extend f x.val = f x := congrArg (fun g : LocallyConstant D A => g x) (h.restrict_extend f)

theorem extend_equivariant {G : Type*} (move : G → X ≃ₜ X)
    (preserve : ∀g, MapsTo (move g) D D) (action : G → A → A)
    (f : LocallyConstant D A)
    (e : ∀g (x : D), f ⟨move g x.val, preserve g x.property⟩ = action g (f x)) :
    ∀g (x : X), h.extend f (move g x) = action g (h.extend f x) := by
  intro g x
  let l := LocallyConstant.comap ⟨move g,(move g).continuous⟩ (h.extend f)
  let r := LocallyConstant.map (action g) (h.extend f)
  have eq : l = r := h.restrict_injective (LocallyConstant.ext fun x => by
    change h.extend f (move g x.val) = action g (h.extend f x.val)
    calc
      _ = f ⟨move g x.val,preserve g x.property⟩ := h.extend_val f _
      _ = action g (f x) := e g x
      _ = _ := congrArg (action g) (h.extend_val f x).symm)
  exact congrArg (fun F : LocallyConstant X A => F x) eq

end Filling
end LeanK6.PeriodMaps.Sphere.Geo.SNC
end
