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

public import LeanK6.Rigidity.Cohomology.Geometry.SNCDeckAveraging
public import Mathlib.Topology.Homotopy.Product

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Product neighborhoods for filling a codimension-two puncture,
and transport of locally constant invariant sections. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open Set Filter Topology
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false

section Product
variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

theorem path_product [PathConnectedSpace X] [PathConnectedSpace Z] :
    PathConnectedSpace (X × Z) := by
  refine ⟨⟨Classical.choice (PathConnectedSpace.nonempty (X:=X)),
    Classical.choice (PathConnectedSpace.nonempty (X:=Z))⟩,?_⟩
  rintro ⟨x,z⟩ ⟨y,w⟩
  exact ⟨(PathConnectedSpace.joined x y).some.prod (PathConnectedSpace.joined z w).some⟩

theorem set_path_product {s : Set X} {t : Set Z} (hs : IsPathConnected s)
    (ht : IsPathConnected t) : IsPathConnected (s ×ˢ t) := by
  letI := isPathConnected_iff_pathConnectedSpace.mp hs
  letI := isPathConnected_iff_pathConnectedSpace.mp ht
  letI := path_product (X:=s) (Z:=t)
  have h : Set.range (fun z : s × t => (z.1.val,z.2.val)) = s ×ˢ t := by
    ext z
    rw [mem_range]
    exact ⟨fun ⟨w,hw⟩ => hw ▸ ⟨w.1.property,w.2.property⟩,
      fun hz => ⟨(⟨z.1,hz.1⟩,⟨z.2,hz.2⟩),rfl⟩⟩
  rw [←h]
  exact isPathConnected_range ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))

theorem locPath_product [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace Z] :
    LocallyPathConnectedSpace (X × Z) :=
  LocallyPathConnectedSpace.of_bases
    (fun p => (path_connected_basis p.1).prod_nhds' (path_connected_basis p.2))
    (fun _ _ h => set_path_product h.1.2 h.2.2)

theorem Filling.product {D : Set X} (fill : Filling D) [LocallyPathConnectedSpace Z] :
    Filling (Prod.fst ⁻¹' D : Set (X × Z)) := by
  rintro O op ⟨x,z⟩ h
  obtain ⟨U,V,hU,hx,hV,hz,hs⟩ := mem_nhds_prod_iff'.mp (op.mem_nhds h)
  obtain ⟨A,oA,xA,sA,neq,cA⟩ := fill U hU x hx
  let B := pathComponentIn V z
  have zB : z ∈ B := mem_pathComponentIn_self hz
  have oB : IsOpen B := (locallyPathConnectedSpace_iff_isOpen_pathComponentIn.mp inferInstance) z V hV
  have sB : B ⊆ V := pathComponentIn_subset
  have cB : IsPathConnected B := isPathConnected_pathComponentIn hz
  refine ⟨A ×ˢ B,oA.prod oB,⟨xA,zB⟩,?_,?_,?_⟩
  · exact fun _ h => hs ⟨sA h.1,sB h.2⟩
  · obtain ⟨a,ha,hda⟩ := neq
    exact ⟨(a,z),⟨ha,zB⟩,hda⟩
  · have eq : (A ×ˢ B) ∩ (Prod.fst ⁻¹' D) = (A ∩ D) ×ˢ B := by
      ext u
      change (u.1 ∈ A ∧ u.2 ∈ B) ∧ u.1 ∈ D ↔ (u.1 ∈ A ∧ u.1 ∈ D) ∧ u.2 ∈ B
      tauto
    rw [eq]
    exact cA.prod cB.isConnected.isPreconnected

end Product

section FillRotation
variable {X Y G A : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {D : Set X} (h : Filling D) (chart : Y ≃ₜ ↥D)
  (m : G → X ≃ₜ X) (m' : G → Y → Y)
  (action : G → A → A)

abbrev EqLC {Z : Type*} [TopologicalSpace Z] (a : G → Z → Z) :=
  {f : LocallyConstant Z A // ∀ g z, f (a g z) = action g (f z)}

variable (p : ∀ g, MapsTo (m g) D D)
  (square : ∀ g y, chart (m' g y) = ⟨m g (chart y).val,p g (chart y).property⟩)

def Filling.toDense (f : EqLC action (fun g => m g)) : EqLC action m' := by
  refine ⟨LocallyConstant.comap ⟨chart,chart.continuous⟩ (Filling.restrict D f.val),?_⟩
  intro g y
  change f.val (chart (m' g y)).val = action g (f.val (chart y).val)
  rw [square]
  exact f.property g (chart y).val

def Filling.fromDense (f : EqLC action m') : EqLC action (fun g => m g) := by
  let w := LocallyConstant.comap ⟨chart.symm,chart.symm.continuous⟩ f.val
  refine ⟨h.extend w,?_⟩
  apply h.extend_equivariant m p action
  intro g x
  have eq := square g (chart.symm x)
  rw [chart.apply_symm_apply] at eq
  change f.val (chart.symm ⟨m g x.val,p g x.property⟩) =
    action g (f.val (chart.symm x))
  rw [←eq,chart.symm_apply_apply]
  exact f.property g _

def Filling.intertwined : EqLC action m' ≃ EqLC action (fun g => m g) where
  toFun := h.fromDense chart m m' action p square
  invFun := Filling.toDense chart m m' action p square
  left_inv f := by
    apply Subtype.ext
    apply LocallyConstant.ext
    intro y
    change h.extend (LocallyConstant.comap ⟨chart.symm,chart.symm.continuous⟩ f.val)
      (chart y).val = f.val y
    rw [h.extend_val]
    exact congrArg f.val (chart.symm_apply_apply y)
  right_inv f := by
    apply Subtype.ext
    apply h.restrict_injective
    apply LocallyConstant.ext
    intro x
    change h.extend (LocallyConstant.comap ⟨chart.symm,chart.symm.continuous⟩
      (Filling.toDense chart m m' action p square f).val) x.val = f.val x.val
    rw [h.extend_val]
    exact congrArg (fun y : ↥D => f.val y.val) (chart.apply_symm_apply x)

end FillRotation

end LeanK6.PeriodMaps.Sphere.Geo.SNC
end

/-! Finite monodromy is killed by powering only the normal
coordinates, since the smooth tangential factor is simply connected. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open LeanK6.PeriodMaps.Atlas LeanK6.PeriodMaps.Atlas.PathClasses
open Set Filter Topology
set_option maxHeartbeats 1050000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false

section Product
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def timesId (q : C(Y,X)) : C(Y × Z,X × Z) :=
  ⟨Prod.map q id,(q.continuous.comp continuous_fst).prodMk continuous_snd⟩

def atZ (z : Z) : C(X,X × Z) := ⟨fun x => (x,z),continuous_id.prodMk continuous_const⟩

def appendId {H : Type*} [Group H] {q : C(Y,X)} (d : Deck q H) :
    Deck (timesId (Z:=Z) q) H where
  onto := by
    rintro ⟨x,z⟩
    obtain ⟨y,rfl⟩ := d.onto x
    exact ⟨(y,z),rfl⟩
  cont := (timesId q).continuous
  op := d.op.prodMap (show IsOpenMap (id : Z → Z) from fun s hs => by simpa only [Set.image_id] using! hs)
  move g := (d.move g).prodCongr (.refl Z)
  mul g h y := Prod.ext (d.mul g h y.1) rfl
  one y := Prod.ext (d.one y.1) rfl
  free g y eq := d.free g y.1 (congrArg Prod.fst eq)
  orbit y z := by
    constructor
    · intro h
      obtain ⟨g,hg⟩ := (d.orbit y.1 z.1).mp (congrArg Prod.fst h)
      exact ⟨g,Prod.ext hg (congrArg (fun w : X × Z => w.2) h)⟩
    · rintro ⟨g,h⟩
      have c := congrArg (fun w : Y × Z => w.2) h
      exact Prod.ext ((d.orbit y.1 z.1).mpr ⟨g,congrArg Prod.fst h⟩) c

theorem split_loop [SimplyConnectedSpace Z] {a : Y} {z : Z}
    (p : Path (a,z) (a,z)) :
    Path.Homotopic p ((p.map continuous_fst).prod (Path.refl z)) := by
  let l : Path a a := p.map continuous_fst
  let u : Path z z := p.map continuous_snd
  obtain ⟨hom⟩ := SimplyConnectedSpace.paths_homotopic u (Path.refl z)
  have eq : l.prod u = p := by
    apply Path.ext
    funext t
    rfl
  exact ⟨(Path.Homotopic.prodHomotopy (Path.Homotopy.refl l) hom).cast eq rfl⟩

end Product

section Gauge
variable (J : Type) [Fintype J] {Z : Type*} [TopologicalSpace Z]
  [SimplyConnectedSpace Z] (z : Z)
  {G I : Type*} [Group G]
  (D : Atlas.Charts (Poly J true × Z) G I)

def transverseHolonomy (x : Poly J true) : FundamentalGroup (Poly J true) x →* G :=
  (D.holonomy (x,z)).comp (push (atZ z : C(Poly J true,Poly J true × Z)).continuous x)

theorem transverse_finite
    (fin : (Set.range (D.holonomy (middle J,z))).Finite) :
    (Set.range (transverseHolonomy J z D (middle J))).Finite :=
  fin.subset (by
    rintro _ ⟨g,rfl⟩
    exact ⟨push (atZ z : C(Poly J true,Poly J true × Z)).continuous (middle J) g,rfl⟩)

variable (r : ℕ) [NeZero r]

abbrev tangentPower := timesId (Z:=Z) (polyPower J r)

theorem transverse_trivial (a x : Poly J true) (b : polyPower J r a = x)
    (h : (transverseHolonomy J z D x).comp
      (pushAt (polyPower J r) b) = 1) :
    ∀ p : Path (a,z) (a,z), D.T (p.map (tangentPower J (Z:=Z) r).continuous) = 1 := by
  subst x
  intro p
  let l : Path a a := p.map continuous_fst
  let q := tangentPower J (Z:=Z) r
  obtain ⟨w⟩ := split_loop p
  have e := D.hom (w.map q)
  have es : ((l.prod (Path.refl z)).map q.continuous) =
      (l.map (polyPower J r).continuous).map (atZ z).continuous := by
    apply Path.ext
    funext t
    rfl
  rw [e,es]
  have h₀ := DFunLike.congr_fun h (loop l)
  change D.holonomy (polyPower J r a,z)
    (push (atZ z : C(Poly J true,Poly J true × Z)).continuous (polyPower J r a)
      (push (polyPower J r).continuous a (loop l))) = 1 at h₀
  change (D.T ((l.map (polyPower J r).continuous).map (atZ z).continuous))⁻¹ = 1 at h₀
  exact inv_eq_one.mp h₀

theorem finite_tangent_gauge
    (fin : (Set.range (D.holonomy (middle J,z))).Finite) :
    ∃ (s : ℕ) (hs : 0 < s), letI : NeZero s := ⟨hs.ne'⟩
      ∃ a : Poly J true, polyPower J s a = middle J ∧
        Nonempty (Gauge D (tangentPower J (Z:=Z) s) (a,z)) := by
  classical
  obtain ⟨s,hs,a,b,h⟩ := kill_finite_monodromy
    (transverseHolonomy J z D (middle J)) (transverse_finite J z D fin)
  letI : NeZero s := ⟨hs.ne'⟩
  letI := poly_path J
  letI := path_product (X:=Poly J true) (Z:=Z)
  exact ⟨s,hs,a,b,⟨Gauge.from_trivial D (tangentPower J (Z:=Z) s) (a,z)
    (transverse_trivial J z D s a (middle J) b h)⟩⟩

end Gauge

end LeanK6.PeriodMaps.Sphere.Geo.SNC
end

/-! Kummer section descent in the presence of a smooth tangential
factor, with no product assumption on the test open sets. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open LeanK6.PeriodMaps.Atlas
open Set Filter Topology
set_option maxHeartbeats 1350000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 170000
set_option linter.unusedSectionVars false

variable (J : Type) {Z : Type*} [TopologicalSpace Z]
  (r : ℕ) [NeZero r] (O : Set (Poly J false × Z))

abbrev tangentDisk := timesId (Z:=Z) (diskPower J r)
abbrev tangentForget := timesId (Z:=Z) (forget J)
abbrev TangentWindow := Above (tangentDisk J (Z:=Z) r) O
abbrev TangentBase := (tangentForget J (Z:=Z)) ⁻¹' O
abbrev TangentHole := Above (tangentPower J (Z:=Z) r) (TangentBase J O)
abbrev TangentCut : Set (TangentWindow J r O) := (fun w => w.val.1) ⁻¹' punctures J

def tangentPuncturedHomeo : (Poly J true × Z) ≃ₜ ↥(Prod.fst ⁻¹' punctures J : Set (Poly J false × Z)) where
  toFun z := ⟨(forget J z.1,z.2),forget_mem J z.1⟩
  invFun w := ((holeHomeo J).symm ⟨w.val.1,w.property⟩,w.val.2)
  left_inv w := Prod.ext ((holeHomeo J).symm_apply_apply w.1) rfl
  right_inv w := by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun t : ↥(punctures J) => t.val)
        ((holeHomeo J).apply_symm_apply ⟨w.val.1,w.property⟩)
    · rfl
  continuous_toFun := (tangentForget J).continuous.subtype_mk (fun z => forget_mem J z.1)
  continuous_invFun := by
    have h : Continuous (fun w : ↥(Prod.fst ⁻¹' punctures J : Set (Poly J false × Z)) =>
        (⟨w.val.1,w.property⟩ : ↥(punctures J))) :=
      (continuous_fst.comp continuous_subtype_val).subtype_mk _
    exact ((holeHomeo J).symm.continuous.comp h).prodMk (continuous_snd.comp continuous_subtype_val)

theorem tangent_commute (w : Poly J true × Z) :
    tangentForget J (tangentPower J r w) = tangentDisk J r (tangentForget J w) :=
  Prod.ext (forget_cover J r w.1) rfl

def tangentChartF (z : TangentHole J r O) : ↥(TangentCut J r O) :=
  ⟨⟨tangentForget J z.val,by
    change tangentDisk J r (tangentForget J z.val) ∈ O
    rw [←tangent_commute]
    exact z.property⟩,forget_mem J z.val.1⟩

def tangentChartB (z : ↥(TangentCut J r O)) : TangentHole J r O := by
  let e := tangentPuncturedHomeo J (Z:=Z)
  let w := (⟨z.val.val,z.property⟩ : ↥(Prod.fst ⁻¹' punctures J : Set (Poly J false × Z)))
  refine ⟨e.symm w,?_⟩
  change tangentForget J (tangentPower J r (e.symm w)) ∈ O
  rw [tangent_commute]
  have he : tangentForget J (e.symm w) = z.val.val :=
    congrArg (fun u : ↥(Prod.fst ⁻¹' punctures J : Set (Poly J false × Z)) => u.val)
      (e.apply_symm_apply w)
  rw [he]
  exact z.val.property

def tangentChart : TangentHole J r O ≃ₜ ↥(TangentCut J r O) where
  toFun := tangentChartF J r O
  invFun := tangentChartB J r O
  left_inv z := Subtype.ext ((tangentPuncturedHomeo J).symm_apply_apply z.val)
  right_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun u : ↥(Prod.fst ⁻¹' punctures J : Set (Poly J false × Z)) => u.val)
      ((tangentPuncturedHomeo J).apply_symm_apply ⟨z.val.val,z.property⟩)
  continuous_toFun := by
    exact (((tangentForget J).continuous.comp continuous_subtype_val).subtype_mk
      (fun z => (tangentChartF J r O z).val.property)).subtype_mk
      (fun z => (tangentChartF J r O z).property)
  continuous_invFun := by
    have k : Continuous (fun z : ↥(TangentCut J r O) =>
        (⟨z.val.val,z.property⟩ : ↥(Prod.fst ⁻¹' punctures J : Set (Poly J false × Z)))) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact ((tangentPuncturedHomeo J).symm.continuous.comp k).subtype_mk
      (fun z => (tangentChartB J r O z).property)

def tangentRotate (g : Labels J r) : TangentWindow J r O ≃ₜ TangentWindow J r O :=
  ((polyMove r J false g).prodCongr (.refl Z)).subtype fun w => by
    have h : coveringMap r J false w.1 = coveringMap r J false (polyMove r J false g w.1) :=
      (polyMap_orbit r J false w.1 _).mpr ⟨g,rfl⟩
    change (coveringMap r J false w.1,w.2) ∈ O ↔
      (coveringMap r J false (polyMove r J false g w.1),w.2) ∈ O
    rw [h]

def tangentRotation : LocalCochains.Rotation (Labels J r) (TangentWindow J r O) where
  move := tangentRotate J r O
  one w := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      apply Subtype.ext
      exact one_mul _
    · rfl
  mul g h w := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      apply Subtype.ext
      change (g i).val.val * (h i).val.val * (w.val.1 i).val =
        (h i).val.val * ((g i).val.val * (w.val.1 i).val)
      rw [mul_left_comm,mul_assoc]
    · rfl

def tangentDeck : Deck (tangentPower J (Z:=Z) r) (Labels J r) := appendId (deck r J)

theorem tangent_preserve (g : Labels J r) :
    Set.MapsTo (tangentRotate J r O g) (TangentCut J r O) (TangentCut J r O) := by
  intro w hw i
  change (g i).val.val * (w.val.1 i).val ≠ 0
  exact mul_ne_zero (g i).val.ne_zero (hw i)

theorem tangent_square (g : Labels J r) (w : TangentHole J r O) :
    tangentChart J r O
      (insideMove (tangentPower J r) (tangentDeck J r) (TangentBase J O) g w) =
      ⟨tangentRotate J r O g (tangentChart J r O w).val,
        tangent_preserve J r O g (tangentChart J r O w).property⟩ := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · exact forget_move J r g w.val.1
  · rfl

variable [Fintype J] [LocallyPathConnectedSpace Z]

theorem tangent_filled (op : IsOpen O) : Filling (TangentCut J r O) :=
  ((show Filling (punctures J) from filled J).product (Z:=Z)).pull_open
    (op.preimage (tangentDisk J r).continuous)

variable [SimplyConnectedSpace Z]
variable {V I : Type*} [AddCommGroup V] [Module ℂ V]
variable (D : Atlas.Charts (Poly J true × Z) (V ≃ₗ[ℂ] V) I)
  (o : Poly J true × Z) (T : Gauge D (tangentPower J r) o)

local instance : PathConnectedSpace (Poly J true) := poly_path J
local instance : LocallyPathConnectedSpace (Poly J true) := poly_locPath J true
local instance : PathConnectedSpace (Poly J true × Z) := path_product
local instance : LocallyPathConnectedSpace (Poly J true × Z) := locPath_product

abbrev tangentRep : Labels J r →* (V ≃ₗ[ℂ] V) :=
  Gauge.deckRep D (tangentPower J r) o T (tangentDeck J r)

def tangentSections (op : IsOpen O) :
    FlatSection D (TangentBase J O) ≃
      LocalCochains.Parallel (tangentRotation J r O) (tangentRep J r D o T) :=
  (descent D (tangentPower J r) o T (tangentDeck J r) (TangentBase J O)
    (op.preimage (tangentForget J).continuous)).trans
    ((tangent_filled J r O op).intertwined (tangentChart J r O) (tangentRotate J r O)
      (insideMove (tangentPower J r) (tangentDeck J r) (TangentBase J O))
      (fun g => (tangentRep J r D o T g).symm) (tangent_preserve J r O) (tangent_square J r O))

def tangentCochains (op : IsOpen O) :
    FlatSection D (TangentBase J O) ≃
      LocalCochains.ZeroCocycle (tangentRotation J r O) (tangentRep J r D o T) :=
  (tangentSections J r O D o T op).trans
    (LocalCochains.zeroCocycleEquiv (tangentRotation J r O) (tangentRep J r D o T))

theorem tangentSections_puncture (op : IsOpen O) (s : FlatSection D (TangentBase J O))
    (w : TangentHole J r O) :
    (tangentSections J r O D o T op s).val (tangentChart J r O w).val =
      T.value w.val (s.val ⟨tangentPower J r w.val,w.property⟩) := by
  let e := tangentChart J r O
  let f := (liftSection D (tangentPower J r) o T (tangentDeck J r) (TangentBase J O) s).val
  let h := tangent_filled J r O op
  change h.extend (LocallyConstant.comap ⟨e.symm,e.symm.continuous⟩ f) (e w).val = _
  rw [h.extend_val]
  change f (e.symm (e w)) = _
  rw [e.symm_apply_apply]
  rfl

def tangentRestrictFlat {U U' : Set (Poly J false × Z)} (j : U' ⊆ U) :
    FlatSection D (TangentBase J U) → FlatSection D (TangentBase J U') := by
  intro f
  refine ⟨fun x => f.val ⟨x.val,j x.property⟩,?_⟩
  obtain ⟨s,hs,e⟩ := f.property
  exact ⟨s,fun i x hx hi => hs i x (j hx) hi,fun x => e ⟨x.val,j x.property⟩⟩

def tangentRestrictParallel {U U' : Set (Poly J false × Z)} (j : U' ⊆ U) :
    LocalCochains.Parallel (tangentRotation J r U) (tangentRep J r D o T) →
    LocalCochains.Parallel (tangentRotation J r U') (tangentRep J r D o T) := by
  intro f
  let q : C(TangentWindow J r U',TangentWindow J r U) :=
    ⟨fun x => ⟨x.val,j x.property⟩,continuous_subtype_val.subtype_mk _⟩
  refine ⟨LocallyConstant.comap q f.val,?_⟩
  intro g w
  change f.val (q (tangentRotate J r U' g w)) = (tangentRep J r D o T g).symm (f.val (q w))
  rw [show q (tangentRotate J r U' g w) = tangentRotate J r U g (q w) from Subtype.ext rfl]
  exact f.property g (q w)

theorem tangentSections_natural {U U' : Set (Poly J false × Z)} (op : IsOpen U) (op' : IsOpen U')
    (j : U' ⊆ U) (s : FlatSection D (TangentBase J U)) :
    tangentRestrictParallel J r D o T j (tangentSections J r U D o T op s) =
      tangentSections J r U' D o T op' (tangentRestrictFlat J D j s) := by
  apply Subtype.ext
  apply (tangent_filled J r U' op').restrict_injective
  apply LocallyConstant.ext
  intro x
  obtain ⟨w,rfl⟩ := (tangentChart J r U').surjective x
  let w' : TangentHole J r U := ⟨w.val,j w.property⟩
  change (tangentSections J r U D o T op s).val (tangentChart J r U w').val =
    (tangentSections J r U' D o T op' (tangentRestrictFlat J D j s)).val (tangentChart J r U' w).val
  rw [tangentSections_puncture,tangentSections_puncture]
  rfl

theorem finite_tangent_sections (z : Z)
    (fin : (Set.range (D.holonomy (middle J,z))).Finite) :
    ∃ (s : ℕ) (hs : 0 < s), letI : NeZero s := ⟨hs.ne'⟩
      ∃ (a : Poly J true) (_ : polyPower J s a = middle J)
        (Q : Gauge D (tangentPower J s) (a,z)), ∀ O : Set (Poly J false × Z), IsOpen O →
          Nonempty (FlatSection D (TangentBase J O) ≃
            LocalCochains.ZeroCocycle (tangentRotation J s O) (tangentRep J s D (a,z) Q)) := by
  obtain ⟨s,hs,a,b,⟨Q⟩⟩ := finite_tangent_gauge J z D fin
  letI : NeZero s := ⟨hs.ne'⟩
  exact ⟨s,hs,a,b,Q,fun O op => ⟨tangentCochains J s O D (a,z) Q op⟩⟩

end LeanK6.PeriodMaps.Sphere.Geo.SNC
end
