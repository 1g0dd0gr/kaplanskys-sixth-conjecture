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

public import LeanK6.Rigidity.Cohomology.Geometry.SNCWinding
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Analysis.Convex.Topology
public import LeanK6.Rigidity.Cohomology.Geometry.SNCFilling
public import LeanK6.Rigidity.Cohomology.Geometry.SNCDescent
public import LeanK6.Rigidity.Cohomology.Boxes.Filling

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Topology and inclusions for the punctured and ambient polydisks. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open Set Metric Filter Topology
set_option maxHeartbeats 700000
set_option linter.unusedVariables false

def punctures (J : Type*) : Set (Poly J false) := {z | ∀ i, (z i).val ≠ 0}

def forget (J : Type*) : C(Poly J true, Poly J false) where
  toFun z i := ⟨(z i).val,(z i).property.1,fun h => Bool.noConfusion h⟩
  continuous_toFun := continuous_pi fun i =>
    (continuous_subtype_val.comp (continuous_apply i)).subtype_mk _

theorem forget_mem (J : Type*) (z : Poly J true) : forget J z ∈ punctures J :=
  fun i => (z i).property.2 rfl

def holeHomeo (J : Type*) : Poly J true ≃ₜ ↥(punctures J) where
  toFun z := ⟨forget J z,forget_mem J z⟩
  invFun z i := ⟨(z.val i).val,(z.val i).property.1,fun _ => z.property i⟩
  left_inv z := funext fun i => Subtype.ext rfl
  right_inv z := Subtype.ext <| funext fun i => Subtype.ext rfl
  continuous_toFun := (forget J).continuous.subtype_mk _
  continuous_invFun := continuous_pi fun i =>
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _

theorem forget_cover (J : Type*) (r : ℕ) [NeZero r] (z : Poly J true) :
    forget J (coveringMap r J true z) = coveringMap r J false (forget J z) :=
  funext fun i => Subtype.ext rfl

theorem forget_move (J : Type*) (r : ℕ) [NeZero r] (g : Labels J r) (z : Poly J true) :
    forget J (polyMove r J true g z) = polyMove r J false g (forget J z) :=
  funext fun i => Subtype.ext rfl

def polyWindow (J : Type*) (b : Bool) : Set (J → ℂ) := {x | ∀ i, x i ∈ window b}

def polyWindowHomeo (J : Type*) (b : Bool) : Poly J b ≃ₜ ↥(polyWindow J b) where
  toFun x := ⟨fun i => (x i).val,fun i => (x i).property⟩
  invFun x i := ⟨x.val i,x.property i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)).subtype_mk _
  continuous_invFun := continuous_pi fun i =>
    ((continuous_apply i).comp continuous_subtype_val).subtype_mk _

theorem polyWindow_open (J : Type*) [Finite J] (b : Bool) : IsOpen (polyWindow J b) := by
  convert isOpen_iInter_of_finite (fun i : J => (window_open b).preimage (continuous_apply i)) using 1
  ext x
  simp [polyWindow,mem_iInter]

theorem poly_locPath (J : Type*) [Fintype J] (b : Bool) : LocallyPathConnectedSpace (Poly J b) := by
  letI : LocallyPathConnectedSpace (J → ℂ) := LocallyPathConnectedSpace.of_bases
    (fun x => Metric.nhds_basis_ball (x:=x)) (fun x r hr => (convex_ball x r).isPathConnected
      ⟨x,Metric.mem_ball_self hr⟩)
  letI := (polyWindow_open J b).locallyPathConnectedSpace
  exact (polyWindowHomeo J b).isOpenEmbedding.locallyPathConnectedSpace

private theorem hole_path : PathConnectedSpace Hole := by
  let e : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall 0 1
  have es : e.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have inject : Function.Injective e := by
    rw [← Set.injOn_univ,←es]
    exact e.injOn
  have ran : range e = ball 0 1 := by
    rw [←image_univ,←es,e.image_source_eq_target]
    exact OpenPartialHomeomorph.univBall_target _ zero_lt_one
  have cs : (e ⁻¹' {(0:ℂ)}).Countable := (subsingleton_singleton.preimage inject).countable
  have hk : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Nat.one_lt_ofNat
  change PathConnectedSpace ↥(window true)
  apply isPathConnected_iff_pathConnectedSpace.mp
  have eq : window true = ball 0 1 ∩ {(0:ℂ)}ᶜ := by
    ext z; simp [window,Metric.mem_ball,dist_zero_right]
  rw [eq,←ran,←image_preimage_eq_range_inter,preimage_compl]
  exact (cs.isPathConnected_compl_of_one_lt_rank hk).image
    (OpenPartialHomeomorph.continuous_univBall 0 1)

theorem poly_path (J : Type*) : PathConnectedSpace (Poly J true) := by
  classical
  letI := hole_path
  refine ⟨⟨fun _ => half⟩,fun x y => ?_⟩
  exact ⟨Path.pi fun i => (PathConnectedSpace.joined (x i) (y i)).some⟩

end LeanK6.PeriodMaps.Sphere.Geo.SNC
end


/-! Extension from the punctured preimage to the branched polydisk. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open LeanK6.PeriodMaps.Atlas LeanK6.PeriodMaps.Atlas.PathClasses
open Set Filter Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 150000
set_option linter.unusedSectionVars false

variable (J : Type) (r : ℕ) [NeZero r]

abbrev diskPower : C(Poly J false,Poly J false) :=
  ⟨coveringMap r J false,polyMap_continuous r J false⟩

abbrev polyPower : C(Poly J true,Poly J true) :=
  ⟨coveringMap r J true,polyMap_continuous r J true⟩

variable (O : Set (Poly J false))

abbrev Window := Above (diskPower J r) O
abbrev CutWindow : Set (Window J r O) := Subtype.val ⁻¹' punctures J
abbrev CutBase := (forget J) ⁻¹' O
abbrev HoleWindow := Above (polyPower J r) (CutBase J O)

def chartAboveF (z : HoleWindow J r O) : ↥(CutWindow J r O) :=
  ⟨⟨forget J z.val,by
    change coveringMap r J false (forget J z.val) ∈ O
    rw [←forget_cover]
    exact z.property⟩,forget_mem J z.val⟩

def chartAboveB (z : ↥(CutWindow J r O)) : HoleWindow J r O := by
  let w := (⟨z.val.val,z.property⟩ : ↥(punctures J))
  refine ⟨(holeHomeo J).symm w,?_⟩
  change forget J (coveringMap r J true ((holeHomeo J).symm w)) ∈ O
  rw [forget_cover]
  have e : forget J ((holeHomeo J).symm w) = z.val.val :=
    congrArg (fun u : ↥(punctures J) => u.val) ((holeHomeo J).apply_symm_apply w)
  rw [e]
  exact z.val.property

def chartAbove : HoleWindow J r O ≃ₜ ↥(CutWindow J r O) where
  toFun := chartAboveF J r O
  invFun := chartAboveB J r O
  left_inv z := Subtype.ext ((holeHomeo J).symm_apply_apply z.val)
  right_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun u : ↥(punctures J) => u.val)
      ((holeHomeo J).apply_symm_apply ⟨z.val.val,z.property⟩)
  continuous_toFun := by
    exact (((forget J).continuous.comp continuous_subtype_val).subtype_mk
      (fun z => (chartAboveF J r O z).val.property)).subtype_mk
      (fun z => (chartAboveF J r O z).property)
  continuous_invFun := by
    have k : Continuous (fun z : ↥(CutWindow J r O) => (⟨z.val.val,z.property⟩ : ↥(punctures J))) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        (fun z : ↥(CutWindow J r O) => z.property)
    exact ((holeHomeo J).symm.continuous.comp k).subtype_mk
      (fun z => (chartAboveB J r O z).property)

def rotateWindow (g : Labels J r) : Window J r O ≃ₜ Window J r O :=
  (polyMove r J false g).subtype fun z => by
    change coveringMap r J false z ∈ O ↔ coveringMap r J false (polyMove r J false g z) ∈ O
    rw [(polyMap_orbit r J false z (polyMove r J false g z)).mpr ⟨g,rfl⟩]

theorem rotate_punctures (g : Labels J r) :
    MapsTo (rotateWindow J r O g) (CutWindow J r O) (CutWindow J r O) := by
  intro z hz
  change ∀ i, (polyMove r J false g z.val i).val ≠ 0
  intro i
  change (g i).val.val * (z.val i).val ≠ 0
  exact mul_ne_zero (g i).val.ne_zero (hz i)

theorem chart_move (g : Labels J r) (z : HoleWindow J r O) :
    chartAbove J r O (insideMove (polyPower J r) (deck r J) (CutBase J O) g z) =
      ⟨rotateWindow J r O g (chartAbove J r O z).val,
        rotate_punctures J r O g (chartAbove J r O z).property⟩ := by
  apply Subtype.ext
  apply Subtype.ext
  exact forget_move J r g z.val

variable [Fintype J]

theorem cut_filled (op : IsOpen O) : Filling (CutWindow J r O) :=
  (show Filling (punctures J) from filled J).pull_open
    (op.preimage (diskPower J r).continuous)

section Equivariance
variable {A : Type*} (action : Labels J r → A → A)

def WindowInvariant :=
  {s : LocallyConstant (Window J r O) A //
    ∀ g x, s (rotateWindow J r O g x) = action g (s x)}

def HoleInvariant :=
  {s : LocallyConstant (HoleWindow J r O) A //
    ∀ g x, s (insideMove (polyPower J r) (deck r J) (CutBase J O) g x) = action g (s x)}

def holeRestriction : WindowInvariant J r O action → HoleInvariant J r O action := by
  intro s
  let e := chartAbove J r O
  refine ⟨LocallyConstant.comap ⟨e,e.continuous⟩ (Filling.restrict _ s.val),?_⟩
  intro g x
  change s.val (e (insideMove (polyPower J r) (deck r J) (CutBase J O) g x)).val =
    action g (s.val (e x).val)
  rw [chart_move]
  exact s.property g (e x).val

def fillHoles (op : IsOpen O) : HoleInvariant J r O action → WindowInvariant J r O action := by
  intro s
  let e := chartAbove J r O
  let f : LocallyConstant (CutWindow J r O) A := LocallyConstant.comap ⟨e.symm,e.symm.continuous⟩ s.val
  refine ⟨(cut_filled J r O op).extend f,?_⟩
  apply (cut_filled J r O op).extend_equivariant (rotateWindow J r O) (rotate_punctures J r O) action
  intro g x
  have he := chart_move J r O g (e.symm x)
  change e (insideMove (polyPower J r) (deck r J) (CutBase J O) g (e.symm x)) =
    ⟨rotateWindow J r O g (e (e.symm x)).val,
      rotate_punctures J r O g (e (e.symm x)).property⟩ at he
  rw [e.apply_symm_apply] at he
  change s.val (e.symm ⟨rotateWindow J r O g x.val,rotate_punctures J r O g x.property⟩) =
    action g (s.val (e.symm x))
  rw [←he,e.symm_apply_apply]
  exact s.property g (e.symm x)

def ambientEquiv (op : IsOpen O) : HoleInvariant J r O action ≃ WindowInvariant J r O action where
  toFun := fillHoles J r O action op
  invFun := holeRestriction J r O action
  left_inv f := by
    apply Subtype.ext
    apply LocallyConstant.ext
    intro x
    let e := chartAbove J r O
    let h := cut_filled J r O op
    change h.extend (LocallyConstant.comap ⟨e.symm,e.symm.continuous⟩ f.val) (e x).val = f.val x
    rw [h.extend_val]
    change f.val (e.symm (e x)) = f.val x
    rw [e.symm_apply_apply]
  right_inv f := by
    apply Subtype.ext
    apply (cut_filled J r O op).restrict_injective
    apply LocallyConstant.ext
    intro x
    let e := chartAbove J r O
    let h := cut_filled J r O op
    let s := (holeRestriction J r O action f).val
    change h.extend (LocallyConstant.comap ⟨e.symm,e.symm.continuous⟩ s) x.val = f.val x.val
    rw [h.extend_val]
    change f.val (e (e.symm x)).val = f.val x.val
    rw [e.apply_symm_apply]

end Equivariance

end LeanK6.PeriodMaps.Sphere.Geo.SNC
end

/-! Canonical, restriction-compatible section comparison for finite
monodromy on the punctured polydisk. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open LeanK6.PeriodMaps.Atlas LeanK6.PeriodMaps.Atlas.PathClasses
open Set Filter Topology
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable (J : Type) [Fintype J] (r : ℕ) [NeZero r]
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]

local instance : PathConnectedSpace (Poly J true) := poly_path J
local instance : LocallyPathConnectedSpace (Poly J true) := poly_locPath J true

variable (D : Atlas.Charts (Poly J true) (V ≃ₗ[K] V) I)
  (o : Poly J true) (T : Gauge D (polyPower J r) o)

abbrev labelAction (g : Labels J r) : V → V :=
  (Gauge.deckRep D (polyPower J r) o T (deck r J) g).symm

def windowSections (O : Set (Poly J false)) (op : IsOpen O) :
    FlatSection D (CutBase J O) ≃ WindowInvariant J r O (labelAction J r D o T) :=
  (descent D (polyPower J r) o T (deck r J) (CutBase J O) (op.preimage (forget J).continuous)).trans
    (ambientEquiv J r O (labelAction J r D o T) op)

theorem windowSections_puncture (O : Set (Poly J false)) (op : IsOpen O)
    (s : FlatSection D (CutBase J O)) (z : HoleWindow J r O) :
    (windowSections J r D o T O op s).val (chartAbove J r O z).val =
      T.value z.val (s.val ⟨polyPower J r z.val,z.property⟩) := by
  let e := chartAbove J r O
  let f := (liftSection D (polyPower J r) o T (deck r J) (CutBase J O) s).val
  let h := cut_filled J r O op
  change h.extend (LocallyConstant.comap ⟨e.symm,e.symm.continuous⟩ f) (e z).val = _
  rw [h.extend_val]
  change f (e.symm (e z)) = _
  rw [e.symm_apply_apply]
  rfl

theorem windowSections_ext (O : Set (Poly J false)) (op : IsOpen O)
    {s t : WindowInvariant J r O (labelAction J r D o T)}
    (h : ∀ z : HoleWindow J r O,
      s.val (chartAbove J r O z).val = t.val (chartAbove J r O z).val) : s = t := by
  apply Subtype.ext
  apply (cut_filled J r O op).restrict_injective
  apply LocallyConstant.ext
  intro x
  obtain ⟨z,rfl⟩ := (chartAbove J r O).surjective x
  exact h z

def restrictFlat {O O' : Set (Poly J false)} (j : O' ⊆ O) :
    FlatSection D (CutBase J O) → FlatSection D (CutBase J O') := by
  intro f
  refine ⟨fun x => f.val ⟨x.val,j x.property⟩,?_⟩
  obtain ⟨s,hs,e⟩ := f.property
  exact ⟨s,fun i x hx hi => hs i x (j hx) hi,fun x => e ⟨x.val,j x.property⟩⟩

def restrictWindow {O O' : Set (Poly J false)} (j : O' ⊆ O) :
    WindowInvariant J r O (labelAction J r D o T) →
      WindowInvariant J r O' (labelAction J r D o T) := by
  intro f
  let k : C(Window J r O',Window J r O) :=
    ⟨fun x => ⟨x.val,j x.property⟩,continuous_subtype_val.subtype_mk _⟩
  refine ⟨LocallyConstant.comap k f.val,?_⟩
  intro g x
  change f.val (k (rotateWindow J r O' g x)) = labelAction J r D o T g (f.val (k x))
  rw [show k (rotateWindow J r O' g x) = rotateWindow J r O g (k x) from Subtype.ext rfl]
  exact f.property g (k x)

theorem windowSections_natural {O O' : Set (Poly J false)} (op : IsOpen O) (op' : IsOpen O')
    (j : O' ⊆ O) (s : FlatSection D (CutBase J O)) :
    restrictWindow J r D o T j (windowSections J r D o T O op s) =
      windowSections J r D o T O' op' (restrictFlat J D j s) := by
  apply windowSections_ext J r D o T O' op'
  intro z
  let z' : HoleWindow J r O := ⟨z.val,j z.property⟩
  change (windowSections J r D o T O op s).val (chartAbove J r O z').val =
    (windowSections J r D o T O' op' (restrictFlat J D j s)).val (chartAbove J r O' z).val
  rw [windowSections_puncture,windowSections_puncture]
  rfl

theorem trivial_at {X Y I G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    (A : Atlas.Charts X G I) (q : C(Y,X)) (a : Y) {x : X} (b : q a = x)
    (h : (A.holonomy x).comp (pushAt q b) = 1) :
    (A.holonomy (q a)).comp (push q.continuous a) = 1 := by
  subst x
  exact h

theorem finite_window_gauge
    (fin : (Set.range (D.holonomy (middle J))).Finite) :
    ∃ (s : ℕ) (hs : 0 < s), letI : NeZero s := ⟨hs.ne'⟩
      ∃ a : Poly J true, polyPower J s a = middle J ∧ Nonempty (Gauge D (polyPower J s) a) := by
  classical
  obtain ⟨s,hs,a,b,h⟩ := kill_finite_monodromy (D.holonomy (middle J)) fin
  letI : NeZero s := ⟨hs.ne'⟩
  exact ⟨s,hs,a,b,⟨Gauge.from_holonomy D (polyPower J s) a (trivial_at D _ a b h)⟩⟩

/-- One exponent, one lift of the basepoint, and one gauge work on all
open sets of the ambient polydisk. -/
theorem finite_window_sections
    (fin : (Set.range (D.holonomy (middle J))).Finite) :
    ∃ (s : ℕ) (hs : 0 < s), letI : NeZero s := ⟨hs.ne'⟩
      ∃ (a : Poly J true) (_ : polyPower J s a = middle J)
        (Q : Gauge D (polyPower J s) a), ∀ O : Set (Poly J false), IsOpen O →
          Nonempty (FlatSection D (CutBase J O) ≃ WindowInvariant J s O (labelAction J s D a Q)) := by
  obtain ⟨s,hs,a,b,⟨Q⟩⟩ := finite_window_gauge J D fin
  letI : NeZero s := ⟨hs.ne'⟩
  exact ⟨s,hs,a,b,Q,fun O op => ⟨windowSections J s D a Q O op⟩⟩

end LeanK6.PeriodMaps.Sphere.Geo.SNC
end
