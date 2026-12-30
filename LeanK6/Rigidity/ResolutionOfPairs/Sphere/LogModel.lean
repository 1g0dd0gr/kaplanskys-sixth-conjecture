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

public import LeanK6.Rigidity.Cohomology.Sphere.RegularBoundary
public import LeanK6.Rigidity.Cohomology.Sphere.StableAtlas
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.DiskModel
public import LeanK6.Rigidity.BoundaryArcs.BranchArcs

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Filter Topology LeanK6.ProjectiveChart
open SNC
open scoped Classical Topology
set_option maxHeartbeats 1200000

section FillPin
variable {M : Type} [Fintype M] {F : Type*} [TopologicalSpace F] (z : F) (i : M)

theorem fullPin_restrict (t : Hole) :
    fullPin z i (diskOfHole t) = tangentForget M (pin z i t) := by
  apply Prod.ext
  · funext j
    change (if j=i then diskOfHole t else SNC.forget M (SNC.middle M) j) =
      SNC.forget M (fun j => if j=i then t else SNC.half) j
    by_cases H : j=i
    · rw [ite_eq_left H]
      apply Subtype.ext
      change t.val = ((if j=i then t else SNC.half) : Hole).val
      rw [ite_eq_left H]
    · rw [ite_eq_right H]
      apply Subtype.ext
      change SNC.half.val = ((if j=i then t else SNC.half) : Hole).val
      rw [ite_eq_right H]
  · rfl

end FillPin

variable {α : Type*} (p : List α) (h : 3 ≤ p.length)
variable {I : Type*} [Fintype I]

theorem goodGerm_of_projective_charts
    (f : CoverArc p h) (g : I → Algebraic.invariantRing p h)
    (M : ℂ → Option I → Option I → ℂ)
    (read : ∀ t : Hole, M t.val = LeanK6.ProjectiveChart.affine (fun i => Algebraic.seen p h f (g i) t.val))
    (charts : ∀ t : Disk, ChartAnalyticAt M t.val)
    (i : I) : Algebraic.GoodGerm p h f (g i) := by
  have Rat {k : Option I} (t : Hole) (nt : M t.val k k ≠ 0) :
      (M t.val none k / M t.val k k) ≠ 0 ∧
      (M t.val (some i) k / M t.val k k)/(M t.val none k / M t.val k k) =
        Algebraic.seen p h f (g i) t.val := by
    rw [read t] at nt ⊢
    exact affine_pivot _ _ nt _
  constructor
  · obtain ⟨k,kn,ka⟩ := charts ⟨0,by simp [window]⟩
    apply ((ka (some i)).meromorphicAt.fun_div (ka none).meromorphicAt).congr
    filter_upwards [Algebraic.eventual_window,(pivot_near kn (ka k)).filter_mono nhdsWithin_le_nhds]
      with t ht nt
    exact (Rat ⟨t,ht⟩ nt).2
  · intro t
    obtain ⟨k,kn,ka⟩ := charts (diskOfHole t)
    apply ((ka (some i)).fun_div (ka none) (Rat t kn).1).congr
    filter_upwards [(window_open true).mem_nhds t.property,pivot_near kn (ka k)] with u hu nu
    exact (Rat ⟨u,hu⟩ nu).2

variable {Y : Type*} [TopologicalSpace Y] {d : ℕ}
variable {j : C(SphereSpace p h,Y)} (A : Boundary j d)
variable (J : C(Y,Option I → Option I → ℂ))

/-- The transverse disk extends across the normal-coordinate origin of the boundary patch.
Only its germ in the unit disk is relevant. -/
def projectivePin (b : ↥((Set.range j)ᶜ)) (i : Fin (A.count b)) (t : ℂ) :
    Option I → Option I → ℂ := by
  letI : Nonempty (Fin (A.count b)) := Fin.pos_iff_nonempty.mp (A.pos b)
  exact J ((A.patch b).whole (fullPin (0 : smoothPart d (A.count b)) i (extendDisk t)))

def ProjectivePins : Prop :=
  ∀ b : ↥((Set.range j)ᶜ), ∀ i : Fin (A.count b), ∀ t : Disk,
    ChartAnalyticAt (projectivePin p h A J b i) t.val

theorem ProjectivePins.transverse (g : I → Algebraic.invariantRing p h)
    (gen : Algebra.adjoin ℂ (Set.range g) = ⊤)
    (agree : ∀ x : SphereSpace p h, J (j x) =
        LeanK6.ProjectiveChart.affine (fun i => Algebraic.sphereInvariantHomeo p h x (g i)))
    (hyp : ProjectivePins p h A J) :
    Transverse p h A := by
  intro b
  letI : Nonempty (Fin (A.count b)) := Fin.pos_iff_nonempty.mp (A.pos b)
  intro i
  let f : CoverArc p h := (A.patch b).part.comp (pin 0 i)
  refine Algebraic.invariant_arcInput_generators p h f (Set.range g) gen ?_
  rintro _ ⟨l,rfl⟩
  refine goodGerm_of_projective_charts p h f g (projectivePin p h A J b i) ?_ (hyp b i) l
  intro t
  unfold projectivePin
  simp only [extendDisk_hole,fullPin_restrict,(A.patch b).square,agree]
  congr 1
  funext k
  unfold Algebraic.seen
  rw [extend_val]
  simp only [f,ContinuousMap.comp_apply]
  apply congrArg (fun z => Algebraic.sphereInvariantHomeo p h ((A.patch b).part z) (g k))
  apply Prod.ext
  · funext u
    by_cases hu : u=i <;> simp [pin,hu]
  · rfl

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end

noncomputable section

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Algebraic

open Topology
open LeanK6.SphereDescent
open LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts

variable {α : Type*} (p : List α) (h : 3 ≤ p.length)

namespace InitialCompactification

variable {p h} (D : InitialCompactification p h)

/-- The leading constant supplies homogeneous coordinates for the regular inclusion, with
every denominator equal to one. -/
def regular :
    RegularProjectiveCoordinates p h D.inclusion D.projector D.enter := by
  apply RegularProjectiveCoordinates.ofRegular p h D.inclusion D.projector D.enter
    (fun i => i.elim 1 D.g)
  intro x
  have e : (fun i : Option (Fin D.n) => invariantEval p h (i.elim 1 D.g) x) =
      ProjectiveChart.homogenize (D.eval x) := by
    funext i
    cases i with
    | none => exact map_one (sphereInvariantHomeo p h x)
    | some i => rfl
  refine ⟨e ▸ ProjectiveChart.homogenize_ne_zero (D.eval x), ?_⟩
  exact congrArg D.projector (Subtype.ext e.symm)

theorem seen (y : Special.SL (Fin p.length)) :
    LocalSystems.Edge.Seen D.enter (sphereBase p h y)
      (Group.conjugatesOfSet (framedSpherePush p h y '' tested p)) :=
  D.regular.seen p h y D.inclusion D.projector D.enter D.closed_inclusion D.projector_smul

end InitialCompactification

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Algebraic
end

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids
open ColoredDisk ColoredDisk.FramedLifts
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 6200

open LeanK6.ProjectiveChart Topology Algebraic
open SNC LocalSystems.Edge
variable {α:Type*} (p:List α) (h:3≤p.length)

namespace LinearSystem
variable {p h} {D:InitialCompactification p h} (L:LinearSystem p h D)

def regular : RegularProjectiveCoordinates p h (fun z:L.Space=>z.val)
    (ProjectiveChart.pi (I:=L.Index)) L.includeX:=by
  apply RegularProjectiveCoordinates.ofRegular p h _ _ _ L.coordinatesFn
  intro x
  have a : (fun i=>invariantEval p h (L.coordinatesFn i) x) ≠ 0 :=
    by rw [L.read]; exact (L.coordinates x).property
  refine ⟨a,?_⟩
  change ProjectiveChart.pi (L.coordinates x) = _
  exact congrArg ProjectiveChart.pi (Subtype.ext (L.read x).symm)

theorem seen (y:Special.SL (Fin p.length)) :
    Seen L.includeX (sphereBase p h y) (aroundSet p (framedSpherePush p h y)) := by
  have cl : IsClosedEmbedding (fun z:L.Space=>z.val):=by
    refine ⟨IsEmbedding.subtypeVal,?_⟩
    rw [Subtype.range_coe]
    exact isClosed_closure
  intro g hg
  exact L.regular.seen p h y _ _ _ cl ProjectiveChart.pi_smul g
    (Group.mem_conjugatesOfSet_iff.mpr ⟨g,hg,IsConj.refl g⟩)

abbrev projection : C(L.Space,D.MatrixSpace) :=
  (partialTraceLeft (Option (Fin D.n)) (Fin L.rank)).comp ⟨Subtype.val,continuous_subtypeVal⟩

theorem transverse {m:ℕ} (A:Boundary L.includeX m) (a:ProjectivePins p h A L.projection) :
    Transverse p h A := by
  refine ProjectivePins.transverse p h A L.projection D.g D.gen ?_ a
  intro x
  exact partialTraceLeft_segre (affineLift D.eval) L.values x

end LinearSystem
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids
open ColoredDisk ColoredDisk.FramedLifts
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 6200

open LeanK6.ProjectiveChart Topology Algebraic
open SNC LocalSystems.Edge
variable {α:Type*} (p:List α) (h:3≤p.length)

namespace LinearSystem
variable {p h} {D:InitialCompactification p h} (L:LinearSystem p h D)
  {m:ℕ} (A:Boundary L.includeX m)

theorem branch_arc {c n : ℕ} [NeZero c]
    (P : Patch (Fin c) (Fin n → ℂ) L.includeX)
    (i : Fin c) (B : Branch.Chart L P.whole) {z : Branch.Offset c n}
    (T : B.Transversal z i) :
    ArcInput p h (P.part.comp (Branch.sweep z i)) := by
  let f := P.part.comp (Branch.sweep z i)
  let F := fun t => P.whole (Branch.fill z i (extendDisk t))
  let J := fun t => L.projection (F t)
  have chart (u : Disk) : ChartAnalyticAt J u.val :=
    partialTraceLeft_chartAnalyticAt (affineLift D.eval) L.values
      (Filter.Eventually.of_forall (fun t => (F t).property)) (T.projective u)
  have agree (x : SphereSpace p h) : L.projection (L.includeX x) =
      LeanK6.ProjectiveChart.affine (fun i => sphereInvariantHomeo p h x (D.g i)) :=
    partialTraceLeft_segre (affineLift D.eval) L.values x
  have e (t : Hole) : J t.val =
      LeanK6.ProjectiveChart.affine (fun i => Algebraic.seen p h f (D.g i) t.val) := by
    unfold J F Algebraic.seen
    rw [extendDisk_hole,Branch.restrict,P.square,agree,extend_val]
    rfl
  refine Algebraic.invariant_arcInput_generators p h f (Set.range D.g) D.gen ?_
  rintro _ ⟨l,rfl⟩
  exact goodGerm_of_projective_charts p h f D.g J e chart l

theorem general_arc {c n : ℕ} [NeZero c]
    (P : Patch (Fin c) (Fin n → ℂ) L.includeX)
    (i : Fin c) (B : Branch.Chart L P.whole)
    {U : Set L.Space} (G : Branch.Stratum P i U) {y : L.Space} (hy : y ∈ U) :
    ∃ z : Branch.Offset c n, P.whole (Branch.fill z i Branch.origin) = y ∧
      ArcInput p h (P.part.comp (Branch.sweep z i)) := by
  obtain ⟨z,e,T⟩ := Branch.at_point i B G hy
  exact ⟨z,e,L.branch_arc P i B T⟩

theorem shifted_arcs (a : L.Holomorphic A)
    (b : ↥((Set.range L.includeX)ᶜ)) (i : Fin (A.count b))
    (z : Branch.Offset (A.count b) (m-A.count b)) :
    letI : Nonempty (Fin (A.count b)) := Fin.pos_iff_nonempty.mp (A.pos b)
    ArcInput p h ((A.patch b).part.comp (Branch.sweep z i)) := by
  let : NeZero (A.count b) := ⟨(A.pos b).ne'⟩
  let P := A.patch b
  obtain ⟨B⟩ := a b
  have G := Branch.stratum P i L.proper_model.2.2.1
  obtain ⟨q,e,hq⟩ := L.general_arc P i B G (Branch.general_center P i z)
  rw [Branch.sweep_eq i q z e] at hq
  exact hq

theorem geometric_arcs (a:L.Holomorphic A) :
    Transverse p h A ∧ ∀y:Special.SL (Fin p.length),
      Seen L.includeX (sphereBase p h y) (aroundSet p (framedSpherePush p h y)) := by
  refine ⟨?_,L.seen⟩
  intro b i
  let : NeZero (A.count b) := ⟨(A.pos b).ne'⟩
  have q := L.shifted_arcs A a b i (SNC.middle _,0)
  rw [Branch.standard] at q
  exact q

end LinearSystem

theorem LogModel.windows (d:LogModel p h) (y:Special.SL (Fin p.length)) :
    ∃(Y:Type) (_τ:TopologicalSpace Y) (_c:CompactSpace Y)
      (j:C(SphereSpace p h,Y)) (m:ℕ) (A:Boundary j m),
      DenseRange j ∧ Transverse p h A ∧ Seen j (sphereBase p h y) (aroundSet p (framedSpherePush p h y)) := by
  obtain ⟨D,L,m,A,a⟩:=d
  obtain ⟨t,s⟩:=L.geometric_arcs A a
  exact ⟨L.Space,inferInstance,inferInstance,L.includeX,m,A,L.proper_model.2.2.1,t,s y⟩

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
