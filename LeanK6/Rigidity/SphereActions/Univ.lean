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

public import LeanK6.Rigidity.SphereActions.Cluster
public import LeanK6.Rigidity.Cohomology.Geometry.GeoEndpoints
public import LeanK6.ColoredSpheres.Cabling.Pole
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

@[expose] public section

set_option autoImplicit false

/-!
§4.1. The configurations labelled by braids form a simply connected covering space of
the space of configurations. The proof uses that the fundamental group of the space of
unordered configurations is the braid group `Disk m` on `m` strands, presented in
`LeanK6.ColoredSpheres.Braid.DiskBraids`.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Filter
open LeanK6.ColoredSpheres.Braid.DiskBraids
open LeanK6.PeriodMaps.Sphere.Geo LeanK6.PeriodMaps.Atlas

section Space
variable {B G : Type*} [TopologicalSpace B] [Group G]

local instance : TopologicalSpace G := ⊥
local instance : DiscreteTopology G := ⟨rfl⟩

/-- The covering space of a transport. -/
abbrev Step.Space (τ : Step B G) := Bundle.TotalSpace G τ.core.Fiber

variable (τ : Step B G)

theorem Step.space_covering : IsCoveringMap (Bundle.TotalSpace.proj : τ.Space → B) :=
  FiberBundle.isCoveringMap

/-- The label of a point of the covering space. -/
def Step.tag {τ : Step B G} (p : τ.Space) : G := p.snd

theorem Step.space_ext {p q : τ.Space} (h : p.proj = q.proj) (e : Step.tag p = Step.tag q) :
    p = q := by
  obtain ⟨x,v⟩ := p
  obtain ⟨y,w⟩ := q
  change x = y at h
  subst h
  change v = w at e
  rw [e]

/-- The labels vary by the steps. -/
theorem Step.tag_near (p : τ.Space) :
    ∀ᶠ p' in 𝓝 p, Step.tag p' = Step.tag p * τ.val p.proj p'.proj := by
  let Z := τ.core
  have src : p ∈ (Z.localTriv p.proj).source := by
    rw [Z.mem_localTriv_source]
    exact mem_near p.proj
  have c : ContinuousAt (fun p' => ((Z.localTriv p.proj) p').2) p :=
    continuous_snd.continuousAt.comp ((Z.localTriv p.proj).continuousAt src)
  filter_upwards [eventually_same c] with p' h
  change Step.tag p' * (τ.val p'.proj p'.proj * (τ.val p.proj p'.proj)⁻¹) =
    Step.tag p * (τ.val p.proj p.proj * (τ.val p.proj p.proj)⁻¹) at h
  rw [τ.self,τ.self,one_mul,inv_one,mul_one,mul_one,mul_inv_eq_iff_eq_mul] at h
  exact h

/-- Points whose labels vary by the steps move continuously. -/
theorem Step.continuousAt_space {Z : Type*} [TopologicalSpace Z] {Φ : Z → τ.Space} {z : Z}
    (h₁ : ContinuousAt (fun z => (Φ z).proj) z)
    (h₂ : ∀ᶠ z' in 𝓝 z, Step.tag (Φ z') = Step.tag (Φ z) * τ.val (Φ z).proj (Φ z').proj) :
    ContinuousAt Φ z := by
  let T := τ.core.localTriv (Φ z).proj
  have src : Φ z ∈ T.source := by
    rw [τ.core.mem_localTriv_source]
    exact mem_near (Φ z).proj
  have back : Φ ⁻¹' T.source ∈ 𝓝 z := by
    filter_upwards [h₁.eventually ((τ.core.isOpen_baseSet (Φ z).proj).mem_nhds
      (mem_near (Φ z).proj))] with z' hz
    exact (τ.core.mem_localTriv_source _ _).mpr hz
  refine (T.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left back).mpr ?_
  refine (h₁.prodMk (continuousAt_const (y := Step.tag (Φ z)))).congr ?_
  filter_upwards [h₂] with z' hz
  refine Prod.ext rfl ?_
  change Step.tag (Φ z) = Step.tag (Φ z') *
    (τ.val (Φ z').proj (Φ z').proj * (τ.val (Φ z).proj (Φ z').proj)⁻¹)
  rw [hz,τ.self,one_mul,mul_inv_cancel_right]

end Space

section Loops
variable {m : ℕ}

/-- For flat labels `f`, transport in `Sheet.atlas m` along the projected path
from parameter `a` to `b` is the braid `(f a)⁻¹ * f b`. -/
theorem transit_flat {p : unitInterval → Conf m} (hp : Continuous p) {f : unitInterval → Disk m}
    (hf : (crossing m).Flat p f) {a b : unitInterval} {g : Disk m}
    (t : (Sheet.atlas m).Transit (fun t => q (p t)) a b g) : g = (f a)⁻¹ * f b := by
  induction t with
  | @piece i a b le inside =>
    have key : f a * (Sheet.gauge i (q (p a)))⁻¹ = f b * (Sheet.gauge i (q (p b)))⁻¹ := by
      refine (isPreconnected_Icc (a := a) (b := b)).induction₂
        (fun s t => f s * (Sheet.gauge i (q (p s)))⁻¹ = f t * (Sheet.gauge i (q (p t)))⁻¹)
        (fun s hs => ?_) (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm)
        (Set.left_mem_Icc.mpr le) (Set.right_mem_Icc.mpr le)
      obtain ⟨z,hz,e⟩ := inside s hs
      obtain ⟨σ,hσ⟩ := ((full m).orbit (p s) z).mp e.symm
      have hx : permute σ (p s) ∈ Sheet.area i := by
        change permute σ (p s) = z at hσ
        rwa [hσ]
      refine nhdsWithin_le_nhds ?_
      filter_upwards [hf s,(hp.tendsto s).eventually (cross_gauge hx)] with t h₁ h₂
      rw [h₁]
      change _ = f s * cross (p s) (p t) * _
      rw [h₂]
      group
    change (Sheet.gauge i (q (p a)))⁻¹ * Sheet.gauge i (q (p b)) = _
    rw [mul_inv_eq_iff_eq_mul] at key
    rw [key]
    group
  | join l r il ir =>
    rw [il,ir]
    group

theorem loop_unique {X : Type*} [TopologicalSpace X] {x : X} {p r : Path x x}
    (h : PathClasses.loop p = PathClasses.loop r) : p.Homotopic r :=
  Path.Homotopic.Quotient.eq.mp (congrArg CategoryTheory.End.asHom h)

/-- A loop of configurations whose labels close up is trivial. -/
theorem loop_trivial {γ : Path (origin m) (origin m)} {f : unitInterval → Disk m}
    (hf : (crossing m).Flat γ f) (h : f 0 = f 1) : γ.Homotopic (Path.refl _) := by
  let γ' := γ.map (full m).cont
  have t := transit_flat γ.continuous hf ((Sheet.atlas m).reads γ')
  rw [h,inv_mul_cancel] at t
  have one : Sheet.read m (PathClasses.loop γ') = 1 := by
    rw [Sheet.read,Charts.holonomy_loop,t,inv_one]
  have triv : PathClasses.loop γ' = PathClasses.loop (Path.refl _) := by
    rw [PathClasses.refl,← Sheet.lift_read (PathClasses.loop γ'),one,map_one]
  have hq := loop_unique triv
  have inj := (full m).covering.injective_path_homotopic_map (origin m) (origin m)
  exact Path.Homotopic.Quotient.eq.mp (inj (Path.Homotopic.Quotient.eq.mpr hq))

end Loops

theorem local_paths {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {f : Y → X} (h : IsLocalHomeomorph f) :
    LocallyPathConnectedSpace Y := by
  letI : ChartedSpace X Y := {
    atlas := Set.univ
    chartAt := fun y => (h y).choose
    mem_chart_source := fun y => (h y).choose_spec.1
    chart_mem_atlas := fun _ => trivial }
  exact ChartedSpace.locallyPathConnectedSpace X Y

/-- It suffices to contract the loops at one point. -/
theorem simply_of_loops {Y : Type*} [TopologicalSpace Y] [PathConnectedSpace Y] (y₀ : Y)
    (h : ∀ γ : Path y₀ y₀, γ.Homotopic (Path.refl _)) : SimplyConnectedSpace Y := by
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance,fun y γ => ?_⟩
  let p := PathConnectedSpace.somePath y₀ y
  have e := Path.Homotopic.Quotient.eq.mpr (h ((p.trans γ).trans p.symm))
  refine Path.Homotopic.Quotient.eq.mp ?_
  rw [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm,Path.Homotopic.Quotient.mk_refl] at e
  rw [Path.Homotopic.Quotient.mk_refl]
  generalize Path.Homotopic.Quotient.mk γ = g at e ⊢
  generalize Path.Homotopic.Quotient.mk p = a at e ⊢
  have k := congrArg (fun z => (a.symm.trans z).trans a) e
  simp only [Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl] at k
  rwa [← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] at k

section Univ
variable {m : ℕ}

variable (m) in
/-- The braids which keep the order of the marks. -/
abbrev Fixing := (positions m).ker

variable (m) in
/-- The transport of the labels, read by the braids which keep the order. -/
def straight : Step (Conf m) (Fixing m) where
  val x y := ⟨positive (rank x) * cross x y * (positive (rank y))⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,positions_positive,positions_positive,cross,
      positions_positive]
    group⟩
  germ x := by
    filter_upwards [(crossing m).germ x] with y hy
    filter_upwards [hy] with z hz
    refine Subtype.ext ?_
    have e : cross x z = cross x y * cross y z := hz
    change positive (rank x) * cross x z * (positive (rank z))⁻¹ =
      positive (rank x) * cross x y * (positive (rank y))⁻¹ *
        (positive (rank y) * cross y z * (positive (rank z))⁻¹)
    rw [e]
    group

local instance : TopologicalSpace (Fixing m) := ⊥
local instance : DiscreteTopology (Fixing m) := ⟨rfl⟩

variable (m) in
/-- The labelled configurations. -/
abbrev Univ := (straight m).Space

namespace Univ

/-- The braid of a labelled configuration. -/
def label (e : Univ m) : Disk m := (Step.tag e).val * positive (rank e.proj)

theorem label_positions (e : Univ m) : positions m e.label = rank e.proj := by
  have h : positions m (Step.tag e).val = 1 := (Step.tag e).property
  rw [label,map_mul,h,positions_positive,one_mul]

/-- The configuration x with the label b. -/
def mk (x : Conf m) (b : Disk m) (h : positions m b = rank x) : Univ m :=
  ⟨x,⟨b * (positive (rank x))⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_inv,positions_positive,h,mul_inv_cancel]⟩⟩

theorem label_mk {x : Conf m} {b : Disk m} (h : positions m b = rank x) : (mk x b h).label = b :=
  inv_mul_cancel_right _ _

theorem ext {e e' : Univ m} (h : e.proj = e'.proj) (h' : e.label = e'.label) : e = e' := by
  refine Step.space_ext _ h (Subtype.ext ?_)
  rw [label,label,h] at h'
  exact mul_right_cancel h'

theorem continuous_proj : Continuous (Bundle.TotalSpace.proj : Univ m → Conf m) :=
  (straight m).space_covering.continuous

theorem label_near (e : Univ m) : ∀ᶠ e' in 𝓝 e, e'.label = e.label * cross e.proj e'.proj := by
  filter_upwards [(straight m).tag_near e] with e' h
  rw [label,label,h]
  change (Step.tag e).val * (positive (rank e.proj) * cross e.proj e'.proj *
    (positive (rank e'.proj))⁻¹) * positive (rank e'.proj) = _
  group

theorem continuousAt_of {Z : Type*} [TopologicalSpace Z] {Φ : Z → Univ m} {z : Z}
    (h₁ : ContinuousAt (fun z => (Φ z).proj) z)
    (h₂ : ∀ᶠ z' in 𝓝 z, (Φ z').label = (Φ z).label * cross (Φ z).proj (Φ z').proj) :
    ContinuousAt Φ z := by
  refine (straight m).continuousAt_space h₁ ?_
  filter_upwards [h₂] with z' h
  refine Subtype.ext ?_
  change (Step.tag (Φ z')).val = (Step.tag (Φ z)).val * (positive (rank (Φ z).proj) *
    cross (Φ z).proj (Φ z').proj * (positive (rank (Φ z').proj))⁻¹)
  rw [label,label] at h
  rw [← mul_assoc,← mul_assoc,← h,mul_inv_cancel_right]

/-- A path of configurations lifts with any label of its origin. -/
theorem along (p : C(unitInterval,Conf m)) {b : Disk m} (h : positions m b = rank (p 0)) :
    ∃ Γ : C(unitInterval,Univ m), (∀ t, (Γ t).proj = p t) ∧ (Γ 0).label = b ∧
      (crossing m).Flat p fun t => (Γ t).label := by
  obtain ⟨Γ,h₁,h₂⟩ := (straight m).space_covering.exists_path_lifts p (mk (p 0) b h) rfl
  have e (t : unitInterval) : (Γ t).proj = p t := congrFun h₁ t
  refine ⟨Γ,e,by rw [h₂,label_mk],fun t => ?_⟩
  filter_upwards [(Γ.continuous.tendsto t).eventually (label_near (Γ t))] with s hs
  rw [hs,e,e]
  rfl

variable (m) in
/-- The base point. -/
def base : Univ m := mk (origin m) 1 (by rw [map_one,rank_origin])

theorem joined_base (e : Univ m) : Joined (base m) e := by
  obtain ⟨p⟩ := PathConnectedSpace.joined e.proj (origin m)
  obtain ⟨Γ,h₁,h₂,-⟩ := along p.toContinuousMap (b := e.label) (by
    rw [label_positions]
    exact congrArg rank p.source.symm)
  have s : Γ 0 = e := ext ((h₁ 0).trans p.source) h₂
  have t : (Γ 1).proj = origin m := (h₁ 1).trans p.target
  have j₁ : Joined e (Γ 1) := ⟨⟨Γ,s,rfl⟩⟩
  have k : positions m (Γ 1).label = 1 := by rw [label_positions,t,rank_origin]
  obtain ⟨g,hg⟩ : ∃ g : Ordinary m, Sheet.read m g = (Γ 1).label⁻¹ := ⟨_,Sheet.read_lift _⟩
  have ker : g ∈ ((full m).track (origin m)).ker := by
    rw [MonoidHom.mem_ker,← Sheet.read_track,hg,map_inv,k,inv_one]
  rw [Deck.track_kernel] at ker
  obtain ⟨a,ha⟩ := ker
  obtain ⟨ℓ,rfl⟩ := PathClasses.onto a
  obtain ⟨Δ,k₁,k₂,k₃⟩ := along ℓ.toContinuousMap (b := 1) (by
    rw [map_one]
    exact (rank_origin (m := m)).symm.trans (congrArg rank ℓ.source.symm))
  have t₁ := transit_flat ℓ.continuous k₃ ((Sheet.atlas m).reads (ℓ.map (full m).cont))
  rw [push_loop] at ha
  rw [← ha,Sheet.read,Charts.holonomy_loop,inv_inj,t₁,k₂,inv_one,one_mul] at hg
  have j₂ : Joined (base m) (Γ 1) :=
    ⟨⟨Δ,ext ((k₁ 0).trans ℓ.source) (by change (Δ 0).label = _; rw [k₂,base,label_mk]),
      ext (((k₁ 1).trans ℓ.target).trans t.symm) hg⟩⟩
  exact j₂.trans j₁.symm

instance : PathConnectedSpace (Univ m) :=
  ⟨⟨base m⟩,fun e e' => (joined_base e).symm.trans (joined_base e')⟩

instance : LocallyPathConnectedSpace (Conf m) := (configurations_open m).locallyPathConnectedSpace

instance : LocallyPathConnectedSpace (Univ m) :=
  local_paths (straight m).space_covering.isLocalHomeomorph

instance : SimplyConnectedSpace (Univ m) := by
  refine simply_of_loops (base m) fun γ => ?_
  let γ' : Path (origin m) (origin m) := γ.map continuous_proj
  have flat : (crossing m).Flat γ' fun t => (γ t).label := fun t =>
    (γ.continuous.tendsto t).eventually (label_near (γ t))
  have h := loop_trivial flat (by rw [γ.source,γ.target])
  have inj := (straight m).space_covering.injective_path_homotopic_map (base m) (base m)
  exact Path.Homotopic.Quotient.eq.mp (inj (Path.Homotopic.Quotient.eq.mpr h))

end Univ
end Univ

end LeanK6.PeriodMaps.Spheres
end
