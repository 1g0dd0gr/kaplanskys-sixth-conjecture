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

public import LeanK6.Rigidity.Cohomology.Sphere.SpecialOrbit
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.TensorProduct.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! The auxiliary special linear factor over the complex numbers,
represented by its determinant-one coordinate algebra. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Special.Coordinates
open Set Topology MvPolynomial
open scoped Classical
set_option maxHeartbeats 1550000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

variable (J : Type) [Fintype J] [DecidableEq J]

abbrev Idx := Option J
abbrev Poly := MvPolynomial (Idx J × Idx J) ℂ

def universal : Matrix (Idx J) (Idx J) (Poly J) := Matrix.of (fun i j => X (i,j))

def equation : Ideal (Poly J) := Ideal.span { (universal J).det-1 }

abbrev Ring := Poly J ⧸ equation J
abbrev project : Poly J →ₐ[ℂ] Ring J := Ideal.Quotient.mkₐ ℂ (equation J)
abbrev entry (i j : Idx J) : Ring J := project J (X (i,j))

def generic : Matrix (Idx J) (Idx J) (Ring J) := (universal J).map (project J)

theorem determinant_map {K L : Type} [CommRing K] [CommRing L]
    (u : K →+* L) (M : Matrix (Idx J) (Idx J) K) : (M.map u).det=u M.det :=
  (u.map_det M).symm

theorem generic_det : (generic J).det = 1 := by
  apply sub_eq_zero.mp
  have h : (project J) ((universal J).det-1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (mem_singleton _))
  rw [map_sub,map_one] at h
  change ((universal J).map (project J).toRingHom).det-1=0
  rw [determinant_map J (project J).toRingHom]
  exact h

variable {S : Type} [CommRing S] [Algebra ℂ S]

theorem evaluatedDet (M : Matrix (Idx J) (Idx J) S) :
    aeval (fun ij : Idx J × Idx J => M ij.1 ij.2) (universal J).det = M.det := by
  let a : Poly J →ₐ[ℂ] S := aeval (fun ij : Idx J × Idx J => M ij.1 ij.2)
  change a (universal J).det = _
  have e : Matrix.map (universal J) a.toRingHom = M :=
    Matrix.ext (fun i j => aeval_X _ _)
  exact (determinant_map J a.toRingHom _).symm.trans (congrArg Matrix.det e)

def fromMatrix (M : Matrix (Idx J) (Idx J) S) (h : M.det=1) : Ring J →ₐ[ℂ] S := by
  let a : Poly J →ₐ[ℂ] S := aeval (fun ij : Idx J × Idx J => M ij.1 ij.2)
  refine Ideal.Quotient.liftₐ (equation J) a ?_
  intro z hz
  have he : equation J ≤ RingHom.ker a.toRingHom := by
    apply Ideal.span_le.mpr
    rintro w (rfl : w=(universal J).det-1)
    change a ((universal J).det-1)=0
    rw [map_sub,map_one]
    exact sub_eq_zero.mpr ((evaluatedDet J M).trans h)
  exact he hz

@[simp] theorem fromMatrix_project (M : Matrix (Idx J) (Idx J) S) (h : M.det=1) (z : Poly J) :
    fromMatrix J M h (project J z) = aeval (fun ij : Idx J × Idx J => M ij.1 ij.2) z := rfl

@[simp] theorem fromMatrix_entry (M : Matrix (Idx J) (Idx J) S) (h : M.det=1) (i j : Idx J) :
    fromMatrix J M h (entry J i j) = M i j := by rw [fromMatrix_project,aeval_X]

theorem algebra_maps_ext {u v : Ring J →ₐ[ℂ] S} (h : ∀i j, u (entry J i j) = v (entry J i j)) :
    u=v := by
  have e : u.comp (project J)=v.comp (project J) := MvPolynomial.algHom_ext (fun ij => h ij.1 ij.2)
  apply DFunLike.ext
  intro z
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (equation J) z
  exact AlgHom.congr_fun e a

theorem generic_image_det (u : Ring J →ₐ[ℂ] S) : ((generic J).map u).det=1 := by
  change ((generic J).map u.toRingHom).det=1
  rw [determinant_map J u.toRingHom,generic_det,map_one]

abbrev Point := Ring J →ₐ[ℂ] ℂ

def eval (M : SL J) : Point J := fromMatrix J M.val M.property

def realize (u : Point J) : SL J := ⟨(generic J).map u,generic_image_det J u⟩

def complexPoints : SL J ≃ Point J where
  toFun := eval J
  invFun := realize J
  left_inv M := Subtype.ext (Matrix.ext (fromMatrix_entry J M.val M.property))
  right_inv u := algebra_maps_ext J (fun i j => fromMatrix_entry J (realize J u).val (realize J u).property i j)

instance pointTopology : TopologicalSpace (Point J) :=
  TopologicalSpace.induced (fun u : Point J => fun z : Ring J => u z) inferInstance

theorem eval_coordinate_cont (z : Ring J) : Continuous (fun u : Point J => u z) :=
  (continuous_apply z).comp continuous_induced_dom

theorem evaluation_cont (z : Ring J) : Continuous (fun M : SL J => eval J M z) := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (equation J) z
  change Continuous (fun M : SL J => aeval (fun ij : Idx J × Idx J => M.val ij.1 ij.2) a)
  induction a using MvPolynomial.induction_on with
  | C c =>
    simpa only [aeval_C,Algebra.algebraMap_self_apply] using! (continuous_const : Continuous fun _ : SL J => c)
  | add _ _ h k => simpa only [map_add] using! h.add k
  | mul_X p i h =>
    have c : Continuous (fun M : SL J => M.val i.1 i.2) :=
      (continuous_apply i.2).comp ((continuous_apply i.1).comp continuous_subtypeVal)
    simpa only [map_mul,aeval_X] using! h.mul c

def complexHomeo : SL J ≃ₜ Point J where
  toEquiv := complexPoints J
  continuous_toFun := continuous_induced_rng.mpr (continuous_pi (evaluation_cont J))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact eval_coordinate_cont J (entry J i j)

theorem formallySmooth : Algebra.FormallySmooth ℂ (Ring J) := by
  apply Algebra.FormallySmooth.of_comp_surjective
  intro B _ _ I sq f
  have hh (ij : Idx J × Idx J) :
      ∃ a : B, (Ideal.Quotient.mk I) a = f (entry J ij.1 ij.2) :=
    Ideal.Quotient.mk_surjective _
  choose w hw using hh
  let M : Matrix (Idx J) (Idx J) B := Matrix.of fun i j => w (i,j)
  have hmap : M.map (Ideal.Quotient.mk I) = (generic J).map f := Matrix.ext (fun i j => hw (i,j))
  have hdet : (Ideal.Quotient.mk I) M.det = 1 := by
    rw [←determinant_map J (Ideal.Quotient.mk I),hmap]
    exact generic_image_det J f
  have hu : IsUnit M.det := (IsNilpotent.isUnit_quotient_mk_iff (show IsNilpotent I from ⟨2,sq⟩)).mp
    (by rw [hdet]; exact isUnit_one)
  let s : Bˣ := hu.unit
  let diag (i : Idx J) : B := if i=none then (s⁻¹).val else 1
  have diag_det : (Matrix.diagonal diag).det = (s⁻¹).val := by
    rw [Matrix.det_diagonal,Fintype.prod_eq_single none]
    · simp [diag]
    · intro i hi
      exact ite_eq_right hi
  let N := Matrix.diagonal diag * M
  have Ndet : N.det=1 := by
    rw [show N.det=(Matrix.diagonal diag * M).det from rfl,Matrix.det_mul,diag_det]
    exact (congrArg (fun z : B => (s⁻¹).val*z) hu.unit_spec).symm.trans (Units.inv_mul s)
  have sm : (Ideal.Quotient.mk I) (s⁻¹).val = 1 := by
    have a := congrArg (Ideal.Quotient.mk I) (Units.inv_mul s)
    rw [map_mul,map_one,show (Ideal.Quotient.mk I) s.val = 1 from
      (congrArg (Ideal.Quotient.mk I) hu.unit_spec).trans hdet,mul_one] at a
    exact a
  refine ⟨fromMatrix J N Ndet,algebra_maps_ext J (fun i j => ?_)⟩
  change (Ideal.Quotient.mk I) (fromMatrix J N Ndet (entry J i j)) = _
  rw [fromMatrix_entry]
  change (Ideal.Quotient.mk I) ((Matrix.diagonal diag * M) i j) = _
  rw [Matrix.diagonal_mul,map_mul,show (Ideal.Quotient.mk I) (M i j) = _ from hw (i,j)]
  have di : Ideal.Quotient.mk I (diag i)=1 := by by_cases hi : i=none <;> simp [diag,hi,sm]
  rw [di,one_mul]

theorem smooth : Algebra.Smooth ℂ (Ring J) where
  formallySmooth := formallySmooth J
  finitePresentation := Algebra.FinitePresentation.quotient
    (Submodule.fg_span_singleton ((universal J).det-1))

end LeanK6.PeriodMaps.Sphere.Geo.Special.Coordinates
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Special.Coordinates
open Set Topology MvPolynomial
open scoped Classical
set_option maxHeartbeats 1550000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

variable (J : Type) [Fintype J] [DecidableEq J]

def signMatrix (g : Equiv.Perm J) : Matrix (Idx J) (Idx J) ℂ :=
  (Special.sign_embed g⁻¹).val

def constMatrix (g : Equiv.Perm J) : Matrix (Idx J) (Idx J) (Ring J) :=
  (signMatrix J g).map (algebraMap ℂ (Ring J))

theorem const_det (g : Equiv.Perm J) : (constMatrix J g).det=1 := by
  rw [constMatrix,determinant_map J (algebraMap ℂ (Ring J)),signMatrix,
    (Special.sign_embed g⁻¹).property,map_one]

theorem const_one : constMatrix J 1 = 1 := by
  simp [constMatrix,signMatrix]

theorem const_mul (g h : Equiv.Perm J) : constMatrix J (g*h)=constMatrix J h*constMatrix J g := by
  change ((Special.sign_embed ((g*h)⁻¹)).val).map _ = _
  rw [mul_inv_rev,map_mul]
  exact Matrix.map_mul (f:=algebraMap ℂ (Ring J))

def pull (g : Equiv.Perm J) : Ring J →ₐ[ℂ] Ring J :=
  fromMatrix J (constMatrix J g * generic J)
    (by rw [Matrix.det_mul,const_det,generic_det,mul_one])

@[simp] theorem pull_entry (g : Equiv.Perm J) (i j : Idx J) :
    pull J g (entry J i j) = (constMatrix J g * generic J) i j := fromMatrix_entry .. 

theorem generic_pull (g : Equiv.Perm J) :
    (generic J).map (pull J g) = constMatrix J g * generic J :=
  Matrix.ext (pull_entry J g)

theorem const_map {S : Type} [CommRing S] [Algebra ℂ S] (u : Ring J →ₐ[ℂ] S)
    (g : Equiv.Perm J) : (constMatrix J g).map u = (signMatrix J g).map (algebraMap ℂ S) := by
  ext i j
  exact u.commutes _

theorem pull_one : pull J 1 = AlgHom.id ℂ (Ring J) := by
  apply algebra_maps_ext
  intro i j
  rw [pull_entry,const_one,one_mul]
  rfl

theorem pull_mul (g h : Equiv.Perm J) : pull J (g*h) = (pull J g).comp (pull J h) := by
  apply algebra_maps_ext
  intro i j
  change pull J (g*h) (entry J i j) = pull J g (pull J h (entry J i j))
  rw [pull_entry,pull_entry,const_mul]
  have e := congrArg (fun M : Matrix (Idx J) (Idx J) (Ring J) => M i j)
    (Matrix.map_mul (L:=constMatrix J h) (M:=generic J) (f:=(pull J g).toRingHom))
  change pull J g ((constMatrix J h * generic J) i j) =
    (((constMatrix J h).map (pull J g)) * (generic J).map (pull J g)) i j at e
  rw [const_map,generic_pull,←mul_assoc] at e
  exact e.symm

def relabelAlg (g : Equiv.Perm J) : Ring J ≃ₐ[ℂ] Ring J where
  __ := pull J g
  invFun := pull J g⁻¹
  left_inv z := by
    change ((pull J g⁻¹).comp (pull J g)) z = z
    rw [←pull_mul,inv_mul_cancel,pull_one]
    rfl
  right_inv z := by
    change ((pull J g).comp (pull J g⁻¹)) z = z
    rw [←pull_mul,mul_inv_cancel,pull_one]
    rfl

def action : Equiv.Perm J →* (Ring J ≃ₐ[ℂ] Ring J) where
  toFun := relabelAlg J
  map_one' := by
    apply DFunLike.ext
    intro z
    change pull J 1 z=z
    rw [pull_one]
    rfl
  map_mul' g h := by
    apply DFunLike.ext
    intro z
    change pull J (g*h) z = ((pull J g).comp (pull J h)) z
    rw [pull_mul]

theorem pull_on_points (g : Equiv.Perm J) (z : SL J) :
    (eval J z).comp (action J g).toAlgHom = eval J (Special.sign_embed g⁻¹ * z) := by
  apply algebra_maps_ext
  intro i j
  change eval J z (pull J g (entry J i j)) = eval J (Special.sign_embed g⁻¹ * z) (entry J i j)
  rw [pull_entry]
  have u : (generic J).map (eval J z) = z.val := Matrix.ext (fromMatrix_entry J z.val z.property)
  have e := congrArg (fun M : Matrix (Idx J) (Idx J) ℂ => M i j)
    (Matrix.map_mul (L:=constMatrix J g) (M:=generic J) (f:=(eval J z).toRingHom))
  change eval J z ((constMatrix J g * generic J) i j) =
    (((constMatrix J g).map (eval J z)) * (generic J).map (eval J z)) i j at e
  rw [const_map,u] at e
  change _ = fromMatrix J _ _ (entry J i j)
  rw [fromMatrix_entry]
  simpa [signMatrix] using! e

def idealMoved (g : Equiv.Perm J) : Ideal (Ring J) :=
  Ideal.span (Set.range fun ij : Idx J × Idx J => pull J g (entry J ij.1 ij.2) - entry J ij.1 ij.2)

theorem no_fixed (g : Equiv.Perm J) (hg : g ≠ 1) : idealMoved J g = ⊤ := by
  let C := constMatrix J g
  let M := generic J
  let D := C*M-M
  have dmem (i j : Idx J) : D i j ∈ idealMoved J g := by
    apply Ideal.subset_span
    exact ⟨(i,j),by change pull J g _ - _ = _; rw [pull_entry]; rfl⟩
  have a : D * M.adjugate = C - 1 := by
    dsimp only [D]
    rw [sub_mul,mul_assoc,Matrix.mul_adjugate,show M.det=1 from generic_det J,
      one_smul,mul_one]
  have m (i j : Idx J) : (C-1) i j ∈ idealMoved J g := by
    rw [←a,Matrix.mul_apply]
    exact Submodule.sum_mem _ (fun k _ => Ideal.mul_mem_right _ _ (dmem i k))
  have ne : ∃ i j : Idx J, signMatrix J g i j ≠ (1 : Matrix (Idx J) (Idx J) ℂ) i j := by
    by_contra! he
    have h : Special.sign_embed g⁻¹ = 1 := Subtype.ext (Matrix.ext he)
    have h' : g⁻¹ = 1 := Special.sign_embed_injective (h.trans (map_one Special.sign_embed).symm)
    exact hg (inv_eq_one.mp h')
  obtain ⟨i,j,ne⟩ := ne
  have H : IsUnit ((C-1) i j) := by
    have e : (C-1) i j = algebraMap ℂ (Ring J) (signMatrix J g i j -
        (1 : Matrix (Idx J) (Idx J) ℂ) i j) := by
      rw [Matrix.sub_apply,map_sub]
      have q := congrArg (fun A : Matrix (Idx J) (Idx J) (Ring J) => A i j)
        (Matrix.map_one (algebraMap ℂ (Ring J)) (map_zero _) (map_one _))
      exact congrArg (fun z : Ring J => C i j - z) q.symm
    rw [e]
    exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne)).map (algebraMap ℂ (Ring J))
  exact Ideal.eq_top_of_isUnit_mem _ (m i j) H

theorem no_fixed_all (g : Equiv.Perm J) (hg : g ≠ 1) :
    Ideal.span (Set.range fun a : Ring J => action J g a-a) = ⊤ := by
  apply top_unique
  rw [←no_fixed J g hg]
  apply Ideal.span_le.mpr
  rintro _ ⟨ij,rfl⟩
  exact Ideal.subset_span ⟨entry J ij.1 ij.2,rfl⟩

end LeanK6.PeriodMaps.Sphere.Geo.Special.Coordinates
end

