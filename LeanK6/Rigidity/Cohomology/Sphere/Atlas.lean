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

public import LeanK6.Rigidity.Cohomology.Sphere.FramedSpherical
public import LeanK6.Rigidity.Cohomology.Geometry.SNCTangent
public import LeanK6.Rigidity.Cohomology.Sphere.SNCAtlasRealize
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Local topology of normalized framed configurations and the auxiliary special linear
factor.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk.FramedLifts Geo.Latitude
open Set Filter Metric Topology
open scoped BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

theorem normed_locPath (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    LocallyPathConnectedSpace E :=
  LocallyPathConnectedSpace.of_bases (fun x => Metric.nhds_basis_ball (x:=x))
    (fun x r h => (convex_ball x r).isPathConnected ⟨x,mem_ball_self h⟩)

def packedMarks {n : ℕ} (u : Fin n → ℂ) : Fin (n+2) → ℂ := Fin.cases 0 (Fin.cases 1 u)

theorem packedMarks_cont (n : ℕ) : Continuous (@packedMarks n) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => exact continuous_const
  | succ i =>
    cases i using Fin.cases with
    | zero => exact continuous_const
    | succ i => exact continuous_apply i

def rawF (n : ℕ) : Set ((Fin n → ℂ) × (Fin (n+3) → ℂ)) :=
  {w | Function.Injective (packedMarks w.1) ∧ ∀ i, w.2 i ≠ 0}

theorem rawF_open (n : ℕ) : IsOpen (rawF n) := by
  have h₁ : IsOpen {w : (Fin n → ℂ) × (Fin (n+3) → ℂ) | Function.Injective (packedMarks w.1)} :=
    (configurations_open (n+2)).preimage ((packedMarks_cont n).comp continuous_fst)
  have h₂ : IsOpen {w : (Fin n → ℂ) × (Fin (n+3) → ℂ) | ∀ i, w.2 i ≠ 0} := by
    let V (i : Fin (n+3)) := {w : (Fin n → ℂ) × (Fin (n+3) → ℂ) | w.2 i ≠ 0}
    have v (i : Fin (n+3)) : IsOpen (V i) :=
      isOpen_ne_fun (show Continuous (fun w : (Fin n → ℂ) × (Fin (n+3) → ℂ) => w.2 i) from
        (continuous_apply i).comp continuous_snd) (continuous_const (y := (0 : ℂ)))
    have eq : {w : (Fin n → ℂ) × (Fin (n+3) → ℂ) | ∀ i, w.2 i ≠ 0} = ⋂ i, V i := by
      ext w
      simp only [mem_setOf_eq,mem_iInter,V]
    rw [eq]
    exact isOpen_iInter_of_finite v
  exact h₁.inter h₂

def rawF_forward {n : ℕ} (x : F n) : rawF n := by
  let y (i : Fin n) := x.1.val i.succ.succ
  have eq : packedMarks y = x.1.val := by
    funext i
    cases i using Fin.cases with
    | zero => exact x.1.property.2.1.symm
    | succ j =>
      cases j using Fin.cases with
      | zero => exact x.1.property.2.2.symm
      | succ k => rfl
  refine ⟨(y,fun i => (x.2 i).val),?_⟩
  change Function.Injective (packedMarks y) ∧ ∀i,(x.2 i).val ≠ 0
  rw [eq]
  exact ⟨x.1.property.1,fun i => (x.2 i).property⟩

def rawF_backward {n : ℕ} (x : rawF n) : F n :=
  (⟨packedMarks x.val.1,x.property.1,rfl,rfl⟩,fun i => ⟨x.val.2 i,x.property.2 i⟩)

def rawF_homeo (n : ℕ) : F n ≃ₜ rawF n where
  toFun := rawF_forward
  invFun := rawF_backward
  left_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      cases i using Fin.cases with
      | zero => exact x.1.property.2.1.symm
      | succ j =>
        cases j using Fin.cases with
        | zero => exact x.1.property.2.2.symm
        | succ k => rfl
    · rfl
  right_inv x := Subtype.ext rfl
  continuous_toFun := by
    have h₁ : Continuous (fun x : F n => fun i : Fin n => x.1.val i.succ.succ) :=
      continuous_pi fun i => (continuous_apply _).comp (continuous_subtypeVal.comp continuous_fst)
    have h₂ : Continuous (fun x : F n => fun i : Fin (n+3) => (x.2 i).val) :=
      continuous_pi fun i => continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd)
    exact (h₁.prodMk h₂).subtype_mk (fun x => (rawF_forward x).property)
  continuous_invFun := by
    have h₁ : Continuous (fun x : rawF n => packedMarks x.val.1) :=
      (packedMarks_cont n).comp (continuous_fst.comp continuous_subtypeVal)
    have h₂ : Continuous (fun x : rawF n => fun i : Fin (n+3) => ⟨x.val.2 i,x.property.2 i⟩ : rawF n → Frames (n+3)) :=
      continuous_pi fun i => ((continuous_apply i).comp (continuous_snd.comp continuous_subtypeVal)).subtype_mk _
    exact (h₁.subtype_mk (fun x => (rawF_backward x).1.property)).prodMk h₂

theorem framed_locPath (n : ℕ) : LocallyPathConnectedSpace (F n) := by
  letI := normed_locPath ((Fin n → ℂ) × (Fin (n+3) → ℂ))
  letI := (rawF_open n).locallyPathConnectedSpace
  exact (rawF_homeo n).isOpenEmbedding.locallyPathConnectedSpace

theorem needle_path : PathConnectedSpace Needle := by
  change PathConnectedSpace ↥({(0:ℂ)}ᶜ : Set ℂ)
  apply isPathConnected_iff_pathConnectedSpace.mp
  exact (countable_singleton _).isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)

theorem ordered_path (n : ℕ) : PathConnectedSpace (Ordered n) := by
  letI := needle_path
  letI : PathConnectedSpace (Frames n) := by
    classical
    refine ⟨⟨fun _ => LeanK6.PeriodMaps.Atlas.Punctures.one.upper⟩,fun x y => ?_⟩
    exact ⟨Path.pi fun i => (PathConnectedSpace.joined (x i) (y i)).some⟩
  exact Geo.SNC.path_product

theorem framed_path (n : ℕ) : PathConnectedSpace (F n) := by
  letI := ordered_path (n+3)
  exact normalize_surj.pathConnectedSpace (normalize n).continuous

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Special
open Set Filter Topology
open scoped BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

variable (J : Type) [Fintype J] [DecidableEq J]

abbrev GLSite := {M : Matrix (Option J) (Option J) ℂ // M.det ≠ 0}

def fixDet (M : GLSite J) : SL J := by
  classical
  let w (i : Option J) := if i=none then M.val.det⁻¹ else (1:ℂ)
  refine ⟨Matrix.diagonal w * M.val,?_⟩
  rw [Matrix.det_mul,Matrix.det_diagonal,Fintype.prod_eq_single none]
  · simp [w,M.property]
  · intro i hi
    exact ite_eq_right hi

def intoGL (M : SL J) : GLSite J := ⟨M.val,by rw [M.property]; exact one_ne_zero⟩

theorem fixDet_intoGL (M : SL J) : fixDet J (intoGL J M) = M := by
  apply Subtype.ext
  have h : (fun i : Option J => if i=none then ((intoGL J M).val.det)⁻¹ else (1:ℂ)) = 1 := by
    funext i
    simp [intoGL,M.property]
  change Matrix.diagonal _ * M.val = M.val
  rw [h,Matrix.diagonal_one',one_mul]

theorem intoGL_cont : Continuous (intoGL J) :=
  continuous_subtypeVal.subtype_mk _

theorem fixDet_cont : Continuous (fixDet J) := by
  classical
  have h (i j : Option J) :
      Continuous (fun M : GLSite J => (if i=none then M.val.det⁻¹ else (1:ℂ))*M.val i j) := by
    have cm : Continuous (fun M : GLSite J => M.val) := continuous_subtypeVal
    have cd : Continuous (fun M : GLSite J => if i=none then M.val.det⁻¹ else (1:ℂ)) := by
      by_cases hi : i=none
      · simp only [hi,ite_true]
        exact cm.matrix_det.inv₀ (fun M : GLSite J => M.property)
      · simp only [hi,ite_false]
        exact continuous_const
    exact cd.mul (cm.matrix_elem i j)
  have hc : Continuous (fun M : GLSite J => (fixDet J M).val) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simpa only [fixDet,Matrix.diagonal_mul] using! h i j
  exact hc.subtype_mk (fun M => (fixDet J M).property)

theorem SL_locPath : LocallyPathConnectedSpace (SL J) := by
  letI := SphericalChart.normed_locPath ((Option J) → (Option J) → ℂ)
  have o : IsOpen {M : (Option J) → (Option J) → ℂ | Matrix.det (M : Matrix (Option J) (Option J) ℂ) ≠ 0} :=
    isOpen_ne_fun continuous_id.matrix_det continuous_const
  letI : LocallyPathConnectedSpace (GLSite J) := o.locallyPathConnectedSpace
  have qo : IsQuotientMap (fixDet J) := by
    apply IsQuotientMap.of_comp (intoGL_cont J) (fixDet_cont J)
    rw [show fixDet J ∘ intoGL J = id from funext (fixDet_intoGL J)]
    exact IsQuotientMap.id
  exact qo.locallyPathConnectedSpace

end LeanK6.PeriodMaps.Sphere.Geo.Special
end


/-! Local connectedness and ambient null charts descend through an
open deck quotient. The second product factor needs only to be
locally path connected and globally simply connected. -/
noncomputable section
namespace LeanK6.PeriodMaps.Atlas.Realize
open LeanK6.PeriodMaps.Sphere.Geo
open Set Filter Metric Topology
set_option maxHeartbeats 1450000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
set_option linter.unusedSectionVars false

section Local
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def StrongBasis (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ O : Set X, IsOpen O → ∀ x∈O, ∃ S : Set X, IsOpen S ∧ x∈S ∧ S⊆O ∧ ContractibleSpace S

structure WeakChart (S : Set X) : Prop where
  op : IsOpen S
  connected : PathConnectedSpace S
  agree {x y : S} (p q : Path x y) :
    Path.Homotopic (p.map continuous_subtypeVal) (q.map continuous_subtypeVal)

def imageHomeo (f : C(X,Y)) (fo : IsOpenMap f) (S : Set X) (so : IsOpen S)
    (inj : Set.InjOn f S) : S ≃ₜ ↥(f '' S) := by
  let k (x : S) : ↥(f '' S) := ⟨f x.val,mem_image_of_mem _ x.property⟩
  have kI : Function.Injective k := fun x y e =>
    Subtype.ext (inj x.property y.property (congrArg Subtype.val e))
  have kS : Function.Surjective k := by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  have kC : Continuous k := (f.continuous.comp continuous_subtypeVal).subtype_mk _
  have kO : IsOpenMap k := by
    intro V hv
    have eq : k '' V = Subtype.val ⁻¹' (f '' (Subtype.val '' V)) := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x.val,⟨x,hx,rfl⟩,rfl⟩
      · rintro ⟨_,⟨x,hx,rfl⟩,e⟩
        exact ⟨x,hx,Subtype.ext e⟩
    rw [eq]
    exact (fo _ (so.isOpenMap_subtypeVal _ hv)).preimage continuous_subtypeVal
  exact (Equiv.ofBijective k ⟨kI,kS⟩).toHomeomorphOfContinuousOpen kC kO

theorem imageHomeo_apply (f : C(X,Y)) (fo : IsOpenMap f) (S : Set X) (so : IsOpen S)
    (inj : Set.InjOn f S) (x : S) : (imageHomeo f fo S so inj x).val = f x.val := rfl

theorem normed_strong (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : StrongBasis E := by
  intro O ho x hx
  obtain ⟨r,hr,le⟩ := Metric.isOpen_iff.mp ho x hx
  exact ⟨ball x r,isOpen_ball,mem_ball_self hr,le,
    (convex_ball x r).contractibleSpace ⟨x,mem_ball_self hr⟩⟩

theorem StrongBasis.openEmbedding (H : StrongBasis Y) {f : X → Y} (e : IsOpenEmbedding f) :
    StrongBasis X := by
  intro O op x hx
  obtain ⟨V,ho,hv,hs,ct⟩ := H (f '' O) (e.isOpenMap O op) (f x) (mem_image_of_mem _ hx)
  let W := f ⁻¹' V
  have wo : IsOpen W := ho.preimage e.continuous
  have eq : f '' W = V := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz
    · intro hy
      obtain ⟨z,hz,rfl⟩ := hs hy
      exact ⟨z,hy,rfl⟩
  have sub : W ⊆ O := by
    intro z hz
    obtain ⟨v,hv,h⟩ := hs hz
    exact e.injective h ▸ hv
  let E := (imageHomeo ⟨f,e.continuous⟩ e.isOpenMap W wo e.injective.injOn).trans
    (Homeomorph.setCongr eq)
  exact ⟨W,wo,hv,sub,E.contractibleSpace_iff.mpr ct⟩

private theorem recast_hom {x y x' y' : X} {p q : Path x y} (h : Path.Homotopic p q)
    (a : x'=x) (b : y'=y) : Path.Homotopic (p.cast a b) (q.cast a b) := by
  subst x' y'
  exact h

theorem WeakChart.image {S : Set X} (H : WeakChart S)
    (f : C(X,Y)) (fo : IsOpenMap f) (inj : Set.InjOn f S) : WeakChart (f '' S) := by
  let e := imageHomeo f fo S H.op inj
  letI := H.connected
  refine ⟨fo S H.op,e.surjective.pathConnectedSpace e.continuous,?_⟩
  intro x y p q
  let u : Path (e.symm x) (e.symm y) := p.map e.symm.continuous
  let v : Path (e.symm x) (e.symm y) := q.map e.symm.continuous
  have eapply (w : ↥(f '' S)) : f (e.symm w).val = w.val :=
    congrArg Subtype.val (e.apply_symm_apply w)
  have h := (H.agree u v).map f
  have h' := recast_hom h (eapply x).symm (eapply y).symm
  have ep : (((u.map continuous_subtypeVal).map f.continuous).cast (eapply x).symm (eapply y).symm) =
      p.map continuous_subtypeVal := Path.ext (funext fun t => eapply (p t))
  have eq : (((v.map continuous_subtypeVal).map f.continuous).cast (eapply x).symm (eapply y).symm) =
      q.map continuous_subtypeVal := Path.ext (funext fun t => eapply (q t))
  rw [ep,eq] at h'
  exact h'

private def productSub (S : Set X) (T : Set Y) : ↥(S ×ˢ T) ≃ₜ (S × T) where
  toFun x := (⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩)
  invFun x := ⟨(x.1.val,x.2.val),x.1.property,x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_fst.comp continuous_subtypeVal).subtype_mk _).prodMk
    ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)
  continuous_invFun := ((continuous_subtypeVal.comp continuous_fst).prodMk
    (continuous_subtypeVal.comp continuous_snd)).subtype_mk _

theorem product_weak [SimplyConnectedSpace Y] {S : Set X} {T : Set Y}
    (sopen : IsOpen S) (topen : IsOpen T) (ctr : ContractibleSpace S)
    (pc : PathConnectedSpace T) : WeakChart (S ×ˢ T) := by
  letI := ctr
  letI := pc
  letI := SNC.path_product (X:=S) (Z:=T)
  let e := productSub S T
  refine ⟨sopen.prod topen,e.symm.surjective.pathConnectedSpace e.symm.continuous,?_⟩
  intro x y p q
  let u : C(↥(S ×ˢ T),S) := ⟨fun w => (e w).1,continuous_fst.comp e.continuous⟩
  let v : C(↥(S ×ˢ T),Y) := ⟨fun w => w.val.2,continuous_snd.comp continuous_subtypeVal⟩
  obtain ⟨h⟩ := SimplyConnectedSpace.paths_homotopic (p.map u.continuous) (q.map u.continuous)
  obtain ⟨g⟩ := SimplyConnectedSpace.paths_homotopic (p.map v.continuous) (q.map v.continuous)
  exact ⟨(Path.Homotopic.prodHomotopy
    (h.map (⟨Subtype.val,continuous_subtypeVal⟩ : C(S,X))) g).cast
      (Path.ext (funext fun _ => rfl)) (Path.ext (funext fun _ => rfl))⟩

theorem small_product_weak (B : StrongBasis X) [LocallyPathConnectedSpace Y] [SimplyConnectedSpace Y]
    (O : Set (X × Y)) (op : IsOpen O) (x : X × Y) (hx : x∈O) :
    ∃ W : Set (X × Y), WeakChart W ∧ x∈W ∧ W⊆O := by
  obtain ⟨U,V,ou,hU,ov,hV,le⟩ := mem_nhds_prod_iff'.mp (op.mem_nhds hx)
  obtain ⟨S,os,hS,ss,ct⟩ := B U ou x.1 hU
  let T := pathComponentIn V x.2
  have ot : IsOpen T := (locallyPathConnectedSpace_iff_isOpen_pathComponentIn.mp inferInstance) _ _ ov
  have ht : x.2∈T := mem_pathComponentIn_self hV
  have pt : PathConnectedSpace T := isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_pathComponentIn hV)
  exact ⟨S ×ˢ T,product_weak os ot ct pt,⟨hS,ht⟩,fun a ha => le ⟨ss ha.1,pathComponentIn_subset ha.2⟩⟩

end Local

section Deck
variable {X Y W H : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
  [Group H] [Finite H] [T2Space X] [T2Space Y]
  [LocallyPathConnectedSpace Y] [SimplyConnectedSpace Y]
  (B : StrongBasis X) {q : C(X × Y,W)} (D : Deck q H)

include B D

theorem deck_product_chart (w : W) : ∃ V : Set W, WeakChart V ∧ w∈V := by
  obtain ⟨x,rfl⟩ := D.onto w
  obtain ⟨U,op,xu,small⟩ := D.slice_neighborhood x
  obtain ⟨P,hp,xp,sub⟩ := small_product_weak B U op x xu
  have inj : Set.InjOn q P := (D.injective small).mono sub
  exact ⟨q '' P,hp.image q D.op inj,mem_image_of_mem _ xp⟩

def deck_product_neighborhoods : Neighborhoods W where
  Index := {V : Set W // WeakChart V}
  U := Subtype.val
  op V := V.property.op
  covers w := by
    obtain ⟨V,c,h⟩ := deck_product_chart B D w
    exact ⟨⟨V,c⟩,h⟩
  pathConnected V := V.property.connected
  ambientHom V := V.property.agree

end Deck

end LeanK6.PeriodMaps.Atlas.Realize
end


/-!
Charts with prescribed based holonomy on the smooth spherical configuration quotient
of §4.6, including the sign-augmented SL factor.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.PeriodMaps.Atlas.Realize
open ColoredDisk.FramedLifts Geo.Latitude
open Set Filter Metric Topology
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

theorem f_strong (n : ℕ) : StrongBasis (F n) :=
  (normed_strong ((Fin n→ℂ) × (Fin (n+3)→ℂ))).openEmbedding
    ((rawF_open n).isOpenEmbedding_subtypeVal.comp (rawF_homeo n).isOpenEmbedding)

theorem length_strong (m : ℕ) (h : 3≤m) : StrongBasis (byLength m h).Space := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm 3 n] at hn
  subst m
  change StrongBasis (F n)
  exact f_strong n

theorem length_path (m : ℕ) (h : 3≤m) : PathConnectedSpace (byLength m h).Space := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm 3 n] at hn
  subst m
  change PathConnectedSpace (F n)
  exact framed_path n

theorem length_locPath (m : ℕ) (h : 3≤m) : LocallyPathConnectedSpace (byLength m h).Space := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm 3 n] at hn
  subst m
  change LocallyPathConnectedSpace (F n)
  exact framed_locPath n

variable {α : Type*} (p : List α) (h : 3≤p.length)
open scoped Classical

def sphereProject : C((byLength p.length h).Space × Special.SL (Fin p.length), SphereSpace p h) :=
  let D := Special.sphereDeck (young p.get) (lengthAction p h)
  ⟨_,D.cont⟩

theorem sphereLocPath : LocallyPathConnectedSpace (SphereSpace p h) := by
  letI := length_locPath p.length h
  letI := Special.SL_locPath (Fin p.length)
  letI := SNC.locPath_product (X:=(byLength p.length h).Space) (Z:=Special.SL (Fin p.length))
  let D := Special.sphereDeck (young p.get) (lengthAction p h)
  exact (D.op.isQuotientMap D.cont D.onto).locallyPathConnectedSpace

theorem spherePath : PathConnectedSpace (SphereSpace p h) := by
  letI := length_path p.length h
  letI := Special.option_simply_connected (Fin p.length)
  letI := SNC.path_product (X:=(byLength p.length h).Space) (Z:=Special.SL (Fin p.length))
  let D := Special.sphereDeck (young p.get) (lengthAction p h)
  exact D.onto.pathConnectedSpace D.cont

def sphereNeighborhoods : Neighborhoods (SphereSpace p h) := by
  letI := Special.hausdorff_SL (J:=Fin p.length)
  letI := Special.option_simply_connected (Fin p.length)
  letI := Special.SL_locPath (Fin p.length)
  exact deck_product_neighborhoods (length_strong p.length h) (q:=sphereProject p h)
    (Special.sphereDeck (young p.get) (lengthAction p h))

theorem sphere_prescribed_holonomy {G : Type*} [Group G] {o : SphereSpace p h}
    (ρ : FundamentalGroup (SphereSpace p h) o →* G) :
    ∃ A : LeanK6.PeriodMaps.Atlas.Charts (SphereSpace p h) G
        (sphereNeighborhoods p h).Index, A.holonomy o = ρ := by
  letI := sphereLocPath p h
  letI := spherePath p h
  exact prescribed_holonomy (sphereNeighborhoods p h) ρ

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
