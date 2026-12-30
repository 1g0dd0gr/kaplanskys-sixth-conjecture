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

public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.DiskModel
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.TangentRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter
open scoped Topology

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.LinearSystem
open LeanK6.ProjectiveChart Topology Algebraic Filter
open SNC
open scoped Classical BigOperators
variable {α : Type*} {p : List α} {h : 3 ≤ p.length}
  {D : InitialCompactification p h} (L : LinearSystem p h D)

structure PolynomialInverse {m : ℕ} {y:L.Space} (A:L.AlgebraicPatch m y) where
  localMap : C(Poly (Fin A.count) false × smoothPart m A.count,L.Space)
  openMap : IsOpenEmbedding localMap
  base : localMap (fun _=>⟨0,by simp [window]⟩,0)=y
  pivot : ∀ z, (localMap z).val A.pivot A.pivot ≠ 0
  interior : ∀ z, localMap z ∈ Set.range L.includeX ↔ ∀i,(z.1 i).val≠0
  radius : ℝ
  positive : 0 < radius
  parameter : ∀ z i, MvPolynomial.eval (L.pivotVec A.pivot (localMap z)) (A.normal i) =
    (radius : ℂ) * (z.1 i).val
  inverse : Branch.Vector A.count (m-A.count) → (L.Index → ℂ)
  analytic : ∀ z ∈ Metric.ball 0 1, AnalyticAt ℂ inverse z
  reads : ∀ z, L.pivotVec A.pivot (localMap z) =
    inverse (ballReparam A.count (m-A.count) z).val

def buildBoundary {m : ℕ}
    (A : ∀ b:↥((Set.range L.includeX)ᶜ), L.AlgebraicPatch m b.val)
    (I : ∀b, L.PolynomialInverse (A b)) : Boundary L.includeX m where
  emb := L.proper_model.2.1
  count b := (A b).count
  pos b := (A b).pos
  bound b := (A b).bound
  patch b := by
    letI : Nonempty (Fin (A b).count) := Fin.pos_iff_nonempty.mp (A b).pos
    exact Patch.ofWhole L.proper_model.2.1 (I b).localMap (I b).openMap (I b).interior
  center b := (I b).base

theorem buildBoundary_holomorphic {m : ℕ}
    (A : ∀ b:↥((Set.range L.includeX)ᶜ), L.AlgebraicPatch m b.val)
    (I : ∀b, L.PolynomialInverse (A b)) : L.Holomorphic (L.buildBoundary A I) := by
  intro b
  exact ⟨⟨(A b).pivot,(I b).pivot,(A b).normal,(I b).radius,(I b).positive,
    (I b).parameter,(I b).inverse,(I b).analytic,(I b).reads⟩⟩

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.LinearSystem
end

noncomputable section

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.LinearSystem
open LeanK6.ProjectiveChart Topology Algebraic SNC Filter
open scoped Classical BigOperators
variable {α : Type*} {p : List α} {h : 3 ≤ p.length}
  {D : InitialCompactification p h} (L : LinearSystem p h D)
  {m : ℕ} {y:L.Space}

namespace AlgebraicPatch
variable {L}
variable (A : L.AlgebraicPatch m y)

def locus : Set (L.Index→ℂ) := {x | x∈A.U ∧ ∀i,MvPolynomial.eval x (A.eqn i)=0}
def neighborhood : Set L.Space :=
  {z | z.val A.pivot A.pivot ≠ 0 ∧ L.pivotVec A.pivot z∈A.U}

theorem open_neighborhood : IsOpen A.neighborhood := by
  have c (i j : L.Index) : Continuous (fun z:L.Space=>z.val i j) := by
    have w : Continuous (fun M : L.Index→L.Index→ℂ => M i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact w.comp continuous_subtypeVal
  let N : Set L.Space := {z | z.val A.pivot A.pivot ≠ 0}
  have op : IsOpen N := isOpen_ne_fun (c _ _) continuous_const
  let g : N→(L.Index→ℂ) := fun z=>L.pivotVec A.pivot z.val
  have cg : Continuous g := continuous_pi fun i =>
    ((c i A.pivot).comp continuous_subtypeVal).div₀
      ((c A.pivot A.pivot).comp continuous_subtypeVal) fun z=>z.property
  have e : A.neighborhood = Subtype.val '' (g ⁻¹' A.U) := by ext z; simp [neighborhood,g,N,and_comm]
  rw [e]
  exact op.isOpenMap_subtypeVal _ (A.openU.preimage cg)

theorem y_neighborhood : y∈A.neighborhood := ⟨A.pivot_ne,A.atU⟩

theorem vec_ne (x:A.locus) : x.val ≠ 0 := by
  obtain ⟨z,hz,e⟩ := (A.exact_locus x.val x.property.1).mp x.property.2
  intro k
  have b := congrFun (e.trans k) A.pivot
  change z.val A.pivot A.pivot / z.val A.pivot A.pivot = 0 at b
  rw [div_self hz] at b
  exact one_ne_zero b

theorem projective_choice (z:L.Space) :
    z.val ∈ Set.range (ProjectiveChart.pi (I:=L.Index)) := by
  apply closure_minimal _ isCompact_range_pi.isClosed z.property
  rintro _ ⟨x,rfl⟩
  exact ⟨_,rfl⟩

theorem vec_rebuild (z : L.Space) (hz : z.val A.pivot A.pivot ≠ 0)
    (e : L.pivotVec A.pivot z ≠ 0) :
    ProjectiveChart.pi ⟨L.pivotVec A.pivot z,e⟩ = z.val := by
  obtain ⟨n,t⟩ := pi_patchRead A.pivot (projective_choice (L:=L) z) hz
  exact t

theorem rebuild_eq (x : A.locus) :
    ∃ z : L.Space, z ∈ A.neighborhood ∧ L.pivotVec A.pivot z=x.val ∧
      ProjectiveChart.pi ⟨x.val,A.vec_ne x⟩ = z.val := by
  obtain ⟨z,hz,e⟩ := (A.exact_locus x.val x.property.1).mp x.property.2
  exact ⟨z,⟨hz,e.symm ▸ x.property.1⟩,e,
    (congrArg ProjectiveChart.pi (Subtype.ext e.symm)).trans
        (A.vec_rebuild z hz (e.symm ▸ A.vec_ne x))⟩

def point (x : A.locus) : L.Space :=
  ⟨ProjectiveChart.pi ⟨x.val,A.vec_ne x⟩, by obtain ⟨z,_,_,h⟩:=A.rebuild_eq x; rw [h]; exact z.property⟩

theorem point_props (x : A.locus) :
    A.point x ∈ A.neighborhood ∧ L.pivotVec A.pivot (A.point x)=x.val := by
  obtain ⟨z,n,e,h⟩ := A.rebuild_eq x
  have j : A.point x=z := Subtype.ext h
  rw [j]
  exact ⟨n,e⟩

def chartEquiv : A.locus ≃ₜ A.neighborhood where
  toFun x := ⟨A.point x,(A.point_props x).1⟩
  invFun z := ⟨L.pivotVec A.pivot z.val,z.property.2,
    (A.exact_locus _ z.property.2).mpr ⟨z.val,z.property.1,rfl⟩⟩
  left_inv x := Subtype.ext (A.point_props x).2
  right_inv z := Subtype.ext (Subtype.ext (A.vec_rebuild z.val z.property.1 _))
  continuous_toFun := ((ProjectiveChart.pi.continuous.comp
    (continuous_subtypeVal.subtype_mk _)).subtype_mk _).subtype_mk _
  continuous_invFun := by
    have c (i : L.Index) : Continuous (fun z : A.neighborhood => z.val.val i A.pivot) := by
      have w : Continuous (fun M : L.Index→L.Index→ℂ => M i A.pivot) :=
        (continuous_apply A.pivot).comp (continuous_apply i)
      exact w.comp (continuous_subtypeVal.comp continuous_subtypeVal)
    exact (continuous_pi fun i=>(c i).div₀ (c A.pivot)
      (fun z=>z.property.1)).subtype_mk _

theorem point_open : IsOpenEmbedding (A.point) :=
  A.open_neighborhood.isOpenEmbedding_subtypeVal.comp (A.chartEquiv).isOpenEmbedding

theorem point_center :
    A.point ⟨L.pivotVec A.pivot y,A.atU,A.center_eqn⟩=y :=
  Subtype.ext (A.vec_rebuild y A.pivot_ne _)

theorem unit_monomial_criterion (x : A.locus) :
    A.point x ∈ Set.range L.includeX ↔ ∀ i, MvPolynomial.eval x.val (A.normal i) ≠ 0 := by
  obtain ⟨move,vec⟩ := A.point_props x
  rw [L.affine_pivot_criterion _ _ move.1]
  change L.pivotVec A.pivot (A.point x) (none,A.pivot.2) ≠ 0 ↔ _
  rw [vec]
  obtain ⟨q,f⟩ := A.divisor x.val x.property.1 x.property.2
  rw [f,mul_ne_zero_iff,and_iff_right q]
  constructor
  · intro h i zi
    apply h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [zi,zero_pow (Nat.ne_of_gt (A.order_pos i))])
  · intro h
    exact Finset.prod_ne_zero_iff.mpr fun i _=>pow_ne_zero _ (h i)

abbrev Z := (Fin A.count→ℂ) × (Fin (m-A.count)→ℂ)

def pinVector (i : Fin A.count) (t : ℂ) : A.Z :=
  (fun j=> if j=i then t else (SNC.forget _ (SNC.middle _) j).val,0)

theorem pinVector_analytic (i : Fin A.count) (t : ℂ) : AnalyticAt ℂ (A.pinVector i) t := by
  apply AnalyticAt.prod _ analyticAt_const
  apply AnalyticAt.pi
  intro j
  by_cases h:j=i
  · simpa only [h,ite_eq_left] using! (analyticAt_id : AnalyticAt ℂ (fun t:ℂ=>t) t)
  · simpa only [h,ite_eq_right,not_false_eq_true] using!
      (analyticAt_const : AnalyticAt ℂ (fun _:ℂ=>(SNC.forget (Fin A.count)
        (SNC.middle (Fin A.count)) j).val) t)

theorem reparam_pin (i : Fin A.count) {t:ℂ} (ht : t ∈ SNC.window false) :
    (ballReparam A.count (m-A.count) (fullPin (0:smoothPart m A.count) i (extendDisk t))).val =
      A.pinVector i t := by
  apply Prod.ext
  · funext j
    change (((fullPin (0:smoothPart m A.count) i (extendDisk t)).1 j) : SNC.Disk).val = _
    by_cases e:j=i
    · simpa [fullPin,pinVector,e] using congrArg Subtype.val (extendDisk_coe (⟨t,ht⟩:SNC.Disk))
    · simp [fullPin,pinVector,e]
  · exact funext (tangentUnits_zero _)

def fromBall (r:ℝ) (hr:0<r) (s : A.Z→(L.Index→ℂ))
    (sc : s 0=L.pivotVec A.pivot y)
    (sa : ∀z∈Metric.ball (0:A.Z) 1, AnalyticAt ℂ s z)
    (f : Metric.ball (0:A.Z) 1→A.locus) (ef : IsOpenEmbedding f)
    (sf : ∀z,(f z).val=s z.val)
    (parameter : ∀z i, MvPolynomial.eval (f z).val (A.normal i) = (r:ℂ)*z.val.1 i) :
    L.PolynomialInverse A := by
  let b := ballReparam A.count (m-A.count)
  let g : C(Poly (Fin A.count) false × smoothPart m A.count,L.Space) :=
    ⟨fun z=>A.point (f (b z)), (A.point_open).continuous.comp (ef.continuous.comp b.continuous)⟩
  refine ⟨g,A.point_open.comp (ef.comp b.isOpenEmbedding),?_,?_,?_,r,hr,?_,s,sa,?_⟩
  · have n : f (b (fun _=>⟨0,by simp [window]⟩,0)) =
        ⟨L.pivotVec A.pivot y,A.atU,A.center_eqn⟩ := by
      apply Subtype.ext
      rw [sf,ballReparam_zero,sc]
    change A.point (f (b (fun _=>⟨0,by simp [window]⟩,0)))=y
    rw [n,A.point_center]
  · intro z
    exact (A.point_props (f (b z))).1.1
  · intro z
    change A.point (f (b z))∈Set.range L.includeX ↔ _
    rw [A.unit_monomial_criterion]
    have rn : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
    constructor
    · intro h i
      have hi : (r:ℂ) * (z.1 i).val ≠ 0 := by simpa only [parameter] using! h i
      exact (mul_ne_zero_iff.mp hi).2
    · intro h i
      rw [parameter]
      exact mul_ne_zero rn (h i)
  · intro z i
    change MvPolynomial.eval (L.pivotVec A.pivot (A.point (f (b z)))) (A.normal i) = _
    rw [(A.point_props (f (b z))).2]
    exact parameter (b z) i
  · intro z
    exact (A.point_props (f (b z))).2.trans (sf (b z))

def allRows (z : L.Index→ℂ) : (Fin A.equations→ℂ) × A.Z :=
  (fun i=>MvPolynomial.eval z (A.eqn i),
   (fun i=>MvPolynomial.eval z (A.normal i),fun i=>MvPolynomial.eval z (A.tangent i)))

theorem allRows_center : A.allRows (L.pivotVec A.pivot y) = 0 :=
  Prod.ext (funext A.center_eqn) (Prod.ext (funext A.center_normal) (funext A.center_tangent))

theorem allRows_analytic (z : L.Index→ℂ) : AnalyticAt ℂ A.allRows z :=
  (LeanK6.SphereSlice.analytic_tuple A.eqn z).prod
    ((LeanK6.SphereSlice.analytic_tuple A.normal z).prod
      (LeanK6.SphereSlice.analytic_tuple A.tangent z))

theorem allRows_strict :
    HasStrictFDerivAt A.allRows
      (A.jacobian : (L.Index→ℂ) →L[ℂ] ((Fin A.equations→ℂ) × A.Z))
      (L.pivotVec A.pivot y) := by
  let z := L.pivotVec A.pivot y
  have e := (LeanK6.SphereSlice.analytic_tuple A.eqn z).hasStrictFDerivAt
  have n := (LeanK6.SphereSlice.analytic_tuple A.normal z).hasStrictFDerivAt
  have t := (LeanK6.SphereSlice.analytic_tuple A.tangent z).hasStrictFDerivAt
  have eq : (fderiv ℂ (fun v i=>MvPolynomial.eval v (A.eqn i)) z).prod
      ((fderiv ℂ (fun v i=>MvPolynomial.eval v (A.normal i)) z).prod
      (fderiv ℂ (fun v i=>MvPolynomial.eval v (A.tangent i)) z)) =
      (A.jacobian : (L.Index→ℂ) →L[ℂ] ((Fin A.equations→ℂ) × A.Z)) := by
    ext1 v
    apply Prod.ext
    · funext i
      exact (LeanK6.SphereSlice.jacobian_tuple A.eqn z v i).trans (A.jac_eqn v i).symm
    · apply Prod.ext
      · funext i
        exact (LeanK6.SphereSlice.jacobian_tuple A.normal z v i).trans (A.jac_normal v i).symm
      · funext i
        exact (LeanK6.SphereSlice.jacobian_tuple A.tangent z v i).trans (A.jac_tangent v i).symm
  rw [←eq]
  exact e.prodMk (n.prodMk t)

theorem exists_inverse : Nonempty (L.PolynomialInverse A) := by
  obtain ⟨r,hr,s,sc,step,f,ef,sf⟩ := LeanK6.SphereSlice.inverse_patch A.allRows
    (L.pivotVec A.pivot y) A.U A.openU A.atU A.allRows_center
    A.allRows_analytic A.jacobian A.allRows_strict
  let e : {v : L.Index→ℂ // v ∈ A.U ∧ (A.allRows v).1 = 0} ≃ₜ A.locus :=
    Homeomorph.setCongr (show {v : L.Index→ℂ | v ∈ A.U ∧ (A.allRows v).1 = 0} = A.locus from by
      ext v
      change v ∈ A.U ∧ (A.allRows v).1 = 0 ↔
        v ∈ A.U ∧ ∀ i, MvPolynomial.eval v (A.eqn i) = 0
      exact and_congr_right fun _ =>
        ⟨fun e i=>congrFun e i,fun q=>funext q⟩)
  let f' := e ∘ f
  have q (z : Metric.ball (0:A.Z) 1) : (f' z).val = s z.val := sf z
  refine ⟨A.fromBall r hr s sc (fun z hz=>(step z hz).2.2) f'
    (e.isOpenEmbedding.comp ef) q ?_⟩
  intro z i
  rw [q]
  exact congrArg (fun p:((Fin A.equations→ℂ) × A.Z)=>p.2.1 i) (step z.val z.property).2.1

end AlgebraicPatch

theorem logModel_of_polynomial {α : Type*} {p : List α} {h : 3≤p.length}
    {D : InitialCompactification p h} (L : LinearSystem p h D)
    (d : L.PolynomialSNC) : LogModel p h := by
  obtain ⟨m,k⟩ := d
  let A := fun b => (k b).some
  let I := fun b => ((A b).exists_inverse).some
  exact ⟨D,L,m,L.buildBoundary A I,L.buildBoundary_holomorphic A I⟩

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.LinearSystem
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Algebraic
theorem LogModel.from_polynomial {α : Type*} {p : List α} {h : 3≤p.length}
    (d : ∃ (D : InitialCompactification p h) (L : LinearSystem p h D), L.PolynomialSNC) :
    LogModel p h := by
  obtain ⟨D,L,A⟩ := d
  exact L.logModel_of_polynomial A

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
