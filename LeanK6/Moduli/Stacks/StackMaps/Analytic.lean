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

public import LeanK6.Moduli.Stacks.StackMaps.LocalMap
public import LeanK6.Moduli.Stacks.ChartMaps.Equation
public import LeanK6.Moduli.Stacks.ChartMaps.Initial

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic
open Set Filter Topology
open scoped ContDiff
set_option synthInstance.maxSize 7000
open CategoryTheory Uniformization

structure Analytic (X : Presentation) (D : Normal X.atlas) : Prop where
  forward : ∀ p, ContDiffAt ℂ ∞ (fun z => (X.point (D.c p z)).val) 0
  inverse : ∀ p : X.Obj, ∃ u : (X.U.I → ℂ) → D.E,
    ContDiffAt ℂ ∞ u (X.point p).val ∧ u (X.point p).val = 0 ∧
    ∀ᶠ q in 𝓝 p, D.c p (u (X.point q).val) = q

namespace Morphism

theorem continuous_eqToHom {B : Orbifold.Atlas} {T : Type} [TopologicalSpace T]
    {u v : T → B.Obj} (hu : Continuous u) (h : ∀ z, u z = v z) :
    Continuous (fun z => (⟨u z,v z,eqToHom (h z)⟩ : Orbifold.Arrow B.Obj)) := by
  have e := funext h
  subst v
  exact B.unit.comp hu

variable {A D Z : Presentation} (f : Morphism A D Z) {N : Normal A.atlas} {K : Normal Z.atlas}

theorem anchored_germ (hN : Analytic A N) (hK : Analytic Z K)
    (d : D.atlas.Orb) (x : A.atlas.Orb) :
    ∃ g : ChartMaps.LocalMap.Germ N K f.localMap
      ((ChartMaps.coordinate A.atlas D.atlas).left (D.atlas.point d)) x, g.Anchored := by
  let b := D.atlas.point d
  let a (z : N.E) : A.Obj × D.Obj := (N.coord x z,b)
  let i := a 0
  have ca : Continuous a := (N.coord x).continuous.prodMk continuous_const
  have m : a 0 ∈ f.U i := f.mem i
  have inside : ∀ᶠ z in 𝓝 0, a z ∈ f.U i :=
    ca.continuousAt.eventually ((f.op i).eventually_mem m)
  let q (z : N.E) := Z.point.symm (f.z.map ((f.branch i).e.symm (base A D (a z))))
  have cq : ContinuousAt q 0 :=
    (Z.point.symm.continuous.comp f.z.continuous).continuousAt.comp
      (((f.branch i).e.symm.continuousAt (f.inside m)).comp (f:=(base A D) ∘ a)
        ((base A D).continuous.comp ca).continuousAt)
  have hq : ContDiffAt ℂ ∞ (fun z => (Z.point (q z)).val) 0 := by
    have hs := f.slice_smooth (x:=N.coord x 0) (d:=b) (i:=i) m
    refine (hs.comp (f:=fun z => (A.point (N.coord x z)).val) 0
      (hN.forward (A.atlas.point x))).congr_of_eventuallyEq ?_
    filter_upwards [inside] with z h
    exact f.slice_eq (x:=N.coord x z) (d:=b) (i:=i) h
  obtain ⟨u,hu,cen,inv⟩ := hK.inverse (q 0)
  let φ (z : N.E) := u (Z.point (q z)).val
  have hol : ContDiffAt ℂ ∞ φ 0 :=
    hu.comp (f:=fun z => (Z.point (q z)).val) 0 hq
  obtain ⟨S,near,hs⟩ := hol.contDiffOn (m:=0) (by simp) (by simp)
  let V := S ∩ {z | a z ∈ f.U i ∧ K.c (q 0) (φ z) = q z}
  have hv : V ∈ 𝓝 0 := inter_mem near (inside.and (cq.eventually inv))
  have into : MapsTo a V (f.U i) := fun _ h => h.2.1
  have hi : i = (A.atlas.point x,b) := by
    change (N.c (A.atlas.point x) 0,b) = _
    rw [N.centre]
  refine ⟨{
    i := i
    y := Z.atlas.vertex (q 0)
    φ := φ
    centred := cen
    hol := hol
    V := V
    near := hv
    cont := hs.continuousOn.mono inter_subset_left
    inside := into
    arrow := fun z h => eqToHom h.2.2.symm
    continuous := ?_ },hi,congrArg f.localMap.atPoint hi,fun z hz => ⟨hz.2.2.symm,rfl⟩⟩
  have hc : Continuous (fun z : V => (⟨a z.val,into z.property⟩ : f.U i)) :=
    (ca.comp continuous_subtypeVal).subtype_mk _
  exact continuous_eqToHom (B:=Z.atlas) ((f.obj i).continuous.comp hc)
    (v:=fun z : V => K.c (q 0) (φ z.val)) (fun z => z.property.2.2.symm)

theorem slice_germ (hN : Analytic A N) (hK : Analytic Z K)
    (d : D.atlas.Orb) (x : A.atlas.Orb) :
    Nonempty (ChartMaps.LocalMap.Germ N K f.localMap
      ((ChartMaps.coordinate A.atlas D.atlas).left (D.atlas.point d)) x) := by
  obtain ⟨g,_⟩ := f.anchored_germ hN hK d x
  exact ⟨g⟩

theorem holomorphic (hN : Analytic A N) (hK : Analytic Z K) (d : D.atlas.Orb) :
    ChartMaps.LocalMap.Slice N K f.localMap d :=
  f.slice_germ hN hK d

end Morphism
end LeanK6.Divisibility.Algebraic
end
