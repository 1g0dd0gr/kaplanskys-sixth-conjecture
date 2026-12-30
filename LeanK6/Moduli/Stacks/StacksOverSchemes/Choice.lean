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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.ChoiceJunction
public import LeanK6.Moduli.Stacks.StackMaps.WeakRefinement

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
set_option synthInstance.maxSize 7000

universe u v
open Topology Set Filter

variable {P Q : Presentation} {X : Space.{u,v}}
  {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]

namespace Choice

variable (a : Chart P X) (b : Chart Q X)
  (R : Cover b.atlas a.atlas P.dim) (S : Cover a.atlas b.atlas Q.dim)

theorem common_sections (x : Q.atlas.Obj) :
    ∃ V ∈ 𝓝 x, ∃ f : C(↥V,R.W.C), ∃ g : C(↥V,S.W.C),
      (∀ t, R.p.map (f t) = S.z.map (g t)) ∧ (∀ t, S.p.map (g t) = Q.point t.val) := by
  obtain ⟨y,hy⟩ := S.surj (Q.point x)
  obtain ⟨z,hz⟩ := R.surj (S.z.map y)
  let e := S.etale.branch S.smooth Q.objects y
  let d := R.etale.branch R.smooth P.objects z
  have he : Q.point x ∈ e.e.target := hy ▸ e.target
  have hd : S.z.map (e.e.symm (Q.point x)) ∈ d.e.target := by
    rw [← hy,e.centre,← hz]
    exact d.target
  let V : Set Q.atlas.Obj := {q | Q.point q ∈ e.e.target ∧
    S.z.map (e.e.symm (Q.point q)) ∈ d.e.target}
  have m : V ∈ 𝓝 x := inter_mem
    ((e.e.open_target.preimage Q.point.continuous).mem_nhds he)
    ((S.z.continuous.continuousAt.comp ((e.e.symm.continuousAt he).comp
      Q.point.continuous.continuousAt)).preimage_mem_nhds (d.e.open_target.mem_nhds hd))
  let g : C(↥V,S.W.C) :=
    ⟨fun t => e.e.symm (Q.point t.val),
      e.e.continuousOn_symm.comp_continuous (Q.point.continuous.comp continuous_subtypeVal)
        (fun t => t.property.1)⟩
  let f : C(↥V,R.W.C) :=
    ⟨fun t => d.e.symm (S.z.map (g t)),
      d.e.continuousOn_symm.comp_continuous (S.z.continuous.comp g.continuous)
        (fun t => t.property.2)⟩
  exact ⟨V,m,f,g,fun t => d.right t.property.2,fun t => e.right t.property.1⟩

include S in
theorem weakSections : (compare a b R.iso).HasWeakSections := by
  apply (compare a b R.iso).weakSections_of_germs (RefineAtlas.small Q)
  intro x
  obtain ⟨V,m,f,g,h,k⟩ := common_sections a b R S x
  let s : C(↥V,(RefineAtlas.atlas P R.p).Obj) :=
    ⟨(RefineAtlas.point P R.p).symm ∘ f,(RefineAtlas.point P R.p).symm.continuous.comp f.continuous⟩
  let e (t : V) : (compare a b R.iso).base.obj (s t) ⟶ t.val :=
    Q.arrow (b.encode (junction a b R S (f t) (g t) (h t)))
      (b.s _) ((b.t _).trans (k t))
  refine ⟨V,m,s,e,?_⟩
  apply (Q.continuous_arrows _).mpr
  exact junction_continuous a b R S f.continuous g.continuous h

def weakRefinement : Orbifold.Atlas.WeakRefinement (RefineAtlas.atlas P R.p) Q.atlas where
  proj := compare a b R.iso
  sections := weakSections a b R S
  continuous_family := induced_arrows a b R.iso
  ops := Q.continuousOps

def equivalence : P.atlas.Orb ≌ Q.atlas.Orb :=
  letI := RefineAtlas.locally Q
  (RefineAtlas.equivalence P R.p R.smooth R.etale R.surj).symm.trans
    (weakRefinement a b R S).equivalence

include S in
theorem compare_equivalence : (compare a b R.iso).induced.IsEquivalence :=
  letI := RefineAtlas.locally Q
  (weakRefinement a b R S).projection_equivalence

end Choice

def Chart.orbEquivalence (a : Chart P X) (b : Chart Q X)
    (ha : Covers a.atlas) (hb : Covers b.atlas) : P.atlas.Orb ≌ Q.atlas.Orb :=
  Choice.equivalence a b (hb P.U P.dim P.objects a.atlas).some
    (ha Q.U Q.dim Q.objects b.atlas).some

end LeanK6.Divisibility.Algebraic.Fibered
end
