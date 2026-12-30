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

public import LeanK6.Moduli.RootStacks.Equations.Complex
public import LeanK6.Moduli.RootStacks.Equations.Slice

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
variable {m r : ℕ} {T : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]

open CategoryTheory Topology Filter
open RootCurve

abbrev Normal (m r : ℕ) := Σ T : Tree m, (chart T r).C

variable [NeZero r] {Y : Type*} [TopologicalSpace Y]

def interpret (T : Tree m) (r : ℕ) [NeZero r] : C((chart T r).C, RootCurve m r) where
  toFun x := (chartPoints T r ℂ x).frame.curve
  continuous_toFun := by
    have h := Principal.read_continuous (sliceDenom T r)
    refine Frame.continuous_curve (f := fun x => (chartPoints T r ℂ x).frame)
      (continuous_pi fun i => (continuous_apply (.inl i : Coordinates T)).comp h)
      (fun _ => continuous_const) ?_
    rintro (j|D)
    · exact continuous_const
    change Continuous fun x => (chartPoints T r ℂ x).sectionVal (.inr D)
    simp only [Slice.sectionVal,Sum.elim_inr]
    split
    next b => exact (continuous_apply (.inr (D.strand b) : Coordinates T)).comp h
    next => exact continuous_const

def normalBase (m r : ℕ) [NeZero r] : C(Normal m r, RootCurve m r) :=
  ⟨fun x => interpret x.1 r x.2,continuous_sigma fun T => (interpret T r).continuous⟩

namespace Local

variable {F : Family m r Y} {hm : 2 ≤ m} {z : Y} {v : Index m → ℂ}

def node (F : Family m r Y) (z : Y) (v : Index m → ℂ) (V : T.Node) : ℂ :=
  v (.inr (Tree.cut V)) * (F.atPoint z).sectionVal (.inr (Tree.cut V))

omit [NeZero r] in
theorem node_eq (b : F.Basis hm T z v) (V : T.Node) :
    node F z v V ^ r = T.normals (F.atPoint z).base V := by
  have e := F.normalize hm b.mem (b.roots (.inr (Tree.cut V)))
  change _ = (Tree.cut V).parameter T _ at e
  rw [Cut.parameter,dite_eq_left (show (Tree.cut V).val ∈ T.vertices from V.val.property)] at e
  exact e

def normalize (b : F.Basis hm T z v) : Slice T r ℂ where
  shape := (T.recover (F.atPoint z).base).1
  root := node F z v
  admissible := by
    rw [funext (node_eq b)]
    exact (Coarse.fromCurve _ b.mem).admissible

omit [NeZero r] in
theorem normalized_eq (b : F.Basis hm T z v) :
    (normalize b).base = Coarse.fromCurve _ b.mem :=
  Coarse.ext rfl (funext (node_eq b))

omit [NeZero r] in
theorem normalized_curve (b : F.Basis hm T z v) :
    (normalize b).base.curve = (F.atPoint z).base := by
  rw [normalized_eq,Coarse.curve_fromCurve]

theorem normalized_section (b : F.Basis hm T z v) (k : Index m) :
    v k * (F.atPoint z).sectionVal k = (normalize b).sectionVal k := by
  rcases k with i|D
  · exact (pow_eq_zero_iff (NeZero.ne r)).mp (F.normalize hm b.mem (b.roots (.inl i)))
  simp only [Slice.sectionVal,Sum.elim_inr]
  split
  next => rfl
  next g => exact b.off D g

def isomorphism (b : F.Basis hm T z v) : Arrow hm (normalize b).frame.curve (F.atPoint z) where
  eq := (normalized_curve b).symm
  scale := v
  ne := b.nonzero
  linear k := by
    change 1 * v k ^ r = changeAt hm (F.atPoint z).tree T (normalize b).base.curve k * _
    rw [one_mul,b.roots,F.fixed,normalized_curve]
    rfl
  sections := normalized_section b

def point (b : F.Basis hm T z v) : (chart T r).C := (chartPoints T r ℂ).symm (normalize b)

theorem interpret_point (b : F.Basis hm T z v) : interpret T r (point b) = (normalize b).frame.curve :=
  congrArg (fun t => t.frame.curve) ((chartPoints T r ℂ).apply_symm_apply (normalize b))

def arrow (b : F.Basis hm T z v) : Arrow hm (interpret T r (point b)) (F.atPoint z) :=
  (interpret_point b).symm ▸ isomorphism b

omit [NeZero r] in
theorem scale_transport {x x' y : RootCurve m r} (e : x = x') (a : Arrow hm x y) (k : Index m) :
    (show Arrow hm x' y from e ▸ a).scale k = a.scale k := by cases e; rfl

theorem arrow_scale (b : F.Basis hm T z v) (k : Index m) : (arrow b).scale k = v k :=
  scale_transport (interpret_point b).symm (isomorphism b) k

theorem lift (F : Family m r Y) (hm : 2 ≤ m) (z : Y) (h : (F.atPoint z).base ∈ T.locus) :
    ∃ U : Set Y, IsOpen U ∧ z ∈ U ∧ ∃ s : C(U,(chart T r).C),
    ∃ a : ∀ u : U, Arrow hm (interpret T r (s u)) (F.atPoint u.val),
      ∀ k, Continuous fun u => (a u).scale k := by
  obtain ⟨t,ht⟩ := F.near_basis hm h
  obtain ⟨U,sub,o,hz⟩ := mem_nhds_iff.mp ht
  have b (u : U) : F.Basis hm T u.val (t u.val) := (sub u.property).1
  have ct (k : Index m) : Continuous fun u : U => t u.val k :=
    continuous_iff_continuousAt.mpr fun u =>
      ((sub u.property).2 k).comp (f := Subtype.val) continuous_subtypeVal.continuousAt
  have cb : Continuous fun u : U => T.recover (F.atPoint u.val).base :=
    continuous_iff_continuousAt.mpr fun u =>
      (recover_continuous (b u).mem).comp (f := fun v : U => (F.atPoint v.val).base)
        (F.base.comp continuous_subtypeVal).continuousAt
  have cp : Continuous fun u : U => point (b u) := by
    apply Principal.continuous_of_read
    refine continuous_pi ?_
    rintro (i|V)
    · exact (continuous_apply i).comp cb.fst
    · exact (ct (.inr (Tree.cut V))).mul
        ((F.sections (.inr (Tree.cut V))).comp continuous_subtypeVal)
  exact ⟨U,o,hz,⟨fun u => point (b u),cp⟩,fun u => arrow (b u),
    fun k => (ct k).congr (fun u => (arrow_scale (b u) k).symm)⟩

end Local

variable [Fact (2 ≤ m)]

theorem chart_sections (x : RootCurve m r) (h : x.base ∈ T.locus) :
    ∃ V : Set (RootCurve m r), IsOpen V ∧ x ∈ V ∧ ∃ s : C(V, (chart T r).C),
    ∃ a : ∀ y : V, interpret T r (s y) ⟶ y.val, ∀ k, Continuous fun y => (a y).scale k := by
  let S := {y : RootCurve m r | y.tree = x.tree}
  have oS : IsOpen S := (isOpen_discrete {(show RootSpace.Label m from x.tree)}).preimage
    RootSpace.continuous_tree
  let F : Family m r S := {
    atPoint := Subtype.val
    tree := x.tree
    fixed := fun y => y.property
    base := RootSpace.continuous_base.comp continuous_subtypeVal
    coeff := fun i => (RootSpace.continuous_coeff i).comp continuous_subtypeVal
    sections := fun i => (RootSpace.continuous_section i).comp continuous_subtypeVal }
  obtain ⟨U,o,hx,s,a,c⟩ := Local.lift F Fact.out ⟨x,rfl⟩ (T := T) h
  let V : Set (RootCurve m r) := Subtype.val '' U
  have k (y : V) : y.val ∈ S := by
    obtain ⟨w,_,e⟩ := y.property
    exact e ▸ w.property
  have l (y : V) : (⟨y.val,k y⟩ : S) ∈ U := by
    obtain ⟨w,hw,e⟩ := y.property
    exact (show w = ⟨y.val,k y⟩ from Subtype.ext e) ▸ hw
  let w : C(V,U) := ⟨fun y => ⟨_,l y⟩,(continuous_subtypeVal.subtype_mk k).subtype_mk l⟩
  exact ⟨V,oS.isOpenMap_subtypeVal _ o,⟨_,hx,rfl⟩,s.comp w,fun y => a (w y),
    fun k => (c k).comp w.continuous⟩

theorem normal_sections (x : RootCurve m r) :
    ∃ V : Set (RootCurve m r), IsOpen V ∧ x ∈ V ∧ ∃ s : C(V, Normal m r),
    ∃ a : ∀ y : V, normalBase m r (s y) ⟶ y.val, ∀ k, Continuous fun y => (a y).scale k := by
  obtain ⟨V,o,h,s,a,c⟩ := chart_sections x x.mem
  exact ⟨V,o,h,⟨fun y => ⟨x.tree,s y⟩,continuous_sigmaMk.comp s.continuous⟩,a,c⟩

end LeanK6.Divisibility.RootAlgebra
end
