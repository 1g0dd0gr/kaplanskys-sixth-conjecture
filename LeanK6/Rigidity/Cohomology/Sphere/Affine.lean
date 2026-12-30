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

public import LeanK6.Rigidity.Cohomology.Sphere.Atlas
public import LeanK6.Rigidity.Cohomology.Sphere.HomogeneousRelabel
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
The normalized framed spherical configurations are the complex points of a smooth
principal open of affine space.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Coordinates
open LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts
open MvPolynomial Set Topology
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 155000
set_option linter.unusedSectionVars false

abbrev Ind (n : ℕ) := Fin n ⊕ Fin (n+3)
abbrev Poly (n : ℕ) := MvPolynomial (Ind n) ℂ
abbrev Off (n : ℕ) := {i : Fin (n+3) × Fin (n+3) // i.1 ≠ i.2}

def wedgeR {S : Type*} [CommRing S] (v w : S × S) : S :=
  v.1 * w.2 - v.2 * w.1

def positions {n : ℕ} {S : Type*} [Zero S] [One S] (x : Ind n → S) : Fin (n+2) → S :=
  Fin.cases 0 (Fin.cases 1 (fun i => x (.inl i)))

def vectors {n : ℕ} {S : Type*} [Zero S] [One S] (x : Ind n → S) : Fin (n+3) → S × S :=
  Fin.cases (1,0) (fun i => (positions x i,1))

def frame {n : ℕ} {S : Type*} (x : Ind n → S) (i : Fin (n+3)) : S := x (.inr i)

@[simp] theorem positions_zero {n : ℕ} {S : Type*} [Zero S] [One S] (x : Ind n → S) :
    positions x 0 = 0 := rfl

@[simp] theorem positions_one {n : ℕ} {S : Type*} [Zero S] [One S] (x : Ind n → S) :
    positions x 1 = 1 := rfl

@[simp] theorem positions_more {n : ℕ} {S : Type*} [Zero S] [One S] (x : Ind n → S) (i : Fin n) :
    positions x i.succ.succ = x (.inl i) := rfl

@[simp] theorem vectors_zero {n : ℕ} {S : Type*} [Zero S] [One S] (x : Ind n → S) :
    vectors x 0 = (1,0) := rfl

@[simp] theorem vectors_succ {n : ℕ} {S : Type*} [Zero S] [One S] (x : Ind n → S) (i : Fin (n+2)) :
    vectors x i.succ = (positions x i,1) := rfl

def boundary (n : ℕ) : Poly n :=
  (∏ i : Fin (n+3), frame (X (R:=ℂ)) i) *
    ∏ j : Off n, wedgeR (vectors (X (R:=ℂ)) j.val.1) (vectors (X (R:=ℂ)) j.val.2)

abbrev Ring (n : ℕ) := Localization.Away (boundary n)
abbrev carrier (n : ℕ) := algebraMap (Poly n) (Ring n)
abbrev coord (n : ℕ) (i : Ind n) : Ring n := carrier n (X i)

theorem polynomial_smooth (n : ℕ) : Algebra.Smooth ℂ (Poly n) where

theorem smooth (n : ℕ) : Algebra.Smooth ℂ (Ring n) := by
  letI := polynomial_smooth n
  letI : Algebra.Smooth (Poly n) (Ring n) := Algebra.Smooth.of_isLocalization_Away (boundary n)
  exact Algebra.Smooth.comp ℂ (Poly n) (Ring n)

theorem positions_map {n : ℕ} {S T : Type*} [CommRing S] [CommRing T]
    (g : S →+* T) (x : Ind n → S) (i : Fin (n+2)) :
    g (positions x i) = positions (g ∘ x) i := by
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    cases i using Fin.cases with
    | zero => exact map_one g
    | succ i => rfl

theorem vectors_map {n : ℕ} {S T : Type*} [CommRing S] [CommRing T]
    (g : S →+* T) (x : Ind n → S) (i : Fin (n+3)) :
    Prod.map g g (vectors x i) = vectors (g ∘ x) i := by
  cases i using Fin.cases with
  | zero => simp
  | succ i => simp [positions_map]

theorem wedge_map {S T : Type*} [CommRing S] [CommRing T]
    (g : S →+* T) (v w : S × S) :
    g (wedgeR v w) = wedgeR (Prod.map g g v) (Prod.map g g w) := by
  simp [wedgeR]

theorem at_boundary {n : ℕ} {S : Type*} [CommRing S] (g : Poly n →+* S) :
    g (boundary n) = (∏ i : Fin (n+3), frame (g ∘ X (R:=ℂ)) i) *
      ∏ j : Off n, wedgeR (vectors (g ∘ X (R:=ℂ)) j.val.1) (vectors (g ∘ X (R:=ℂ)) j.val.2) := by
  simp only [boundary,map_mul,map_prod,wedge_map,vectors_map,frame,Function.comp_apply]

theorem eval_boundary {n : ℕ} {S : Type*} [CommRing S] [Algebra ℂ S]
    (x : Ind n → S) :
    aeval x (boundary n) = (∏ i : Fin (n+3), frame x i) *
      ∏ j : Off n, wedgeR (vectors x j.val.1) (vectors x j.val.2) := by
  have e : (aeval x).toRingHom ∘ X (R:=ℂ) = x :=
    funext (aeval_X x)
  simpa only [e] using! at_boundary (aeval x).toRingHom

theorem wedge_nonzero_iff {n : ℕ} (x : Ind n → ℂ) :
    (∀ i j : Fin (n+3), i ≠ j → wedgeR (vectors x i) (vectors x j) ≠ 0) ↔
      Function.Injective (positions x) := by
  constructor
  · intro h i j e
    by_contra nne
    apply h i.succ j.succ (Ne.symm (fun h' => nne (Fin.succ_injective _ h'.symm)))
    simp [wedgeR,e]
  · intro h i j ne
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (ne rfl).elim
      | succ j => simp [wedgeR]
    | succ i =>
      cases j using Fin.cases with
      | zero => simp [wedgeR]
      | succ j => simpa [wedgeR,sub_ne_zero] using! (fun e => ne (congrArg Fin.succ (h e)) :
          positions x i ≠ positions x j)

theorem allowed {n : ℕ} (x : Ind n → ℂ) :
    aeval x (boundary n) ≠ 0 ↔
      Function.Injective (positions x) ∧ ∀ i : Fin (n+3), frame x i ≠ 0 := by
  rw [eval_boundary,mul_ne_zero_iff,Finset.prod_ne_zero_iff,Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ,true_implies]
  constructor
  · rintro ⟨f,w⟩
    exact ⟨(wedge_nonzero_iff x).mp (fun i j ne => w ⟨(i,j),ne⟩),f⟩
  · rintro ⟨p,f⟩
    exact ⟨f,fun j => (wedge_nonzero_iff x).mpr p _ _ j.property⟩

def readings {n : ℕ} (f : F n) : Ind n → ℂ :=
  Sum.elim (fun i => f.1.val i.succ.succ) (fun i => (f.2 i).val)

theorem readings_positions {n : ℕ} (f : F n) : positions (readings f) = f.1.val := by
  funext i
  cases i using Fin.cases with
  | zero => exact f.1.property.2.1.symm
  | succ i =>
    cases i using Fin.cases with
    | zero => exact f.1.property.2.2.symm
    | succ i => rfl

theorem readings_allowed {n : ℕ} (f : F n) : aeval (readings f) (boundary n) ≠ 0 :=
  (allowed (readings f)).mpr
    ⟨readings_positions f ▸ f.1.property.1,fun i => (f.2 i).property⟩

abbrev Point (n : ℕ) := Ring n →ₐ[ℂ] ℂ

def extend {n : ℕ} {S : Type*} [CommRing S] [Algebra ℂ S]
    (g : Poly n →ₐ[ℂ] S) (h : IsUnit (g (boundary n))) : Ring n →ₐ[ℂ] S where
  __ := IsLocalization.Away.lift (boundary n) (g:=g.toRingHom) h
  commutes' z := by
    change IsLocalization.Away.lift (boundary n) (g:=g.toRingHom) h
      ((algebraMap ℂ (Ring n)) z) = _
    rw [IsScalarTower.algebraMap_apply ℂ (Poly n) (Ring n),IsLocalization.Away.lift_eq]
    exact g.commutes z

@[simp] theorem extend_carrier {n : ℕ} {S : Type*} [CommRing S] [Algebra ℂ S]
    (g : Poly n →ₐ[ℂ] S) (h : IsUnit (g (boundary n))) (b : Poly n) :
    extend g h (carrier n b) = g b := IsLocalization.Away.lift_eq _ h b

theorem algHom_ext {n : ℕ} {S : Type*} [CommRing S] [Algebra ℂ S]
    {u v : Ring n →ₐ[ℂ] S} (eq : ∀ i, u (coord n i) = v (coord n i)) : u=v := by
  apply DFunLike.ext
  intro y
  let i : Poly n →ₐ[ℂ] Ring n := IsScalarTower.toAlgHom ℂ _ _
  have e : u.comp i = v.comp i := MvPolynomial.algHom_ext eq
  have hh : u.toRingHom = v.toRingHom :=
    IsLocalization.ringHom_ext (Submonoid.powers (boundary n)) (congrArg AlgHom.toRingHom e)
  exact RingHom.congr_fun hh y

def evalAt {n : ℕ} (f : F n) : Point n :=
  extend (aeval (readings f)) (isUnit_iff_ne_zero.mpr (readings_allowed f))

@[simp] theorem evalAt_carrier {n : ℕ} (f : F n) (b : Poly n) :
    evalAt f (carrier n b) = aeval (readings f) b := extend_carrier .. 

@[simp] theorem evalAt_coord {n : ℕ} (f : F n) (i : Ind n) :
    evalAt f (coord n i) = readings f i := by rw [evalAt_carrier,aeval_X]

def recover {n : ℕ} (p : Point n) : F n := by
  let x := fun i => p (coord n i)
  have hx : aeval x (boundary n) ≠ 0 := by
    let i : Poly n →ₐ[ℂ] Ring n := IsScalarTower.toAlgHom ℂ _ _
    have e : aeval x = p.comp i := MvPolynomial.algHom_ext (fun j => aeval_X x j)
    rw [e]
    exact ((IsLocalization.Away.algebraMap_isUnit (S:=Ring n) (boundary n)).map
      p.toMonoidHom).ne_zero
  let h := (allowed x).mp hx
  exact (⟨positions x,h.1,rfl,rfl⟩,fun j => ⟨frame x j,h.2 j⟩)

theorem recover_readings {n : ℕ} (p : Point n) (i : Ind n) :
    readings (recover p) i = p (coord n i) := by cases i <;> rfl

theorem readings_injective {n : ℕ} : Function.Injective (readings (n:=n)) := by
  intro f g e
  apply Prod.ext
  · apply Subtype.ext
    rw [←readings_positions f,←readings_positions g,e]
  · funext i
    exact Subtype.ext (congrFun e (.inr i))

theorem recover_evalAt {n : ℕ} (f : F n) : recover (evalAt f) = f := by
  apply readings_injective
  funext i
  rw [recover_readings,evalAt_coord]

theorem evalAt_recover {n : ℕ} (p : Point n) : evalAt (recover p)=p :=
  algHom_ext (fun i => (evalAt_coord _ i).trans (recover_readings _ i))

def complexPoints (n : ℕ) : F n ≃ Point n :=
  ⟨evalAt,recover,recover_evalAt,evalAt_recover⟩

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Coordinates
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Coordinates
open scoped Classical BigOperators
open MvPolynomial
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

variable {n : ℕ} {S : Type*} [CommRing S]

def Good (x : Ind n → S) : Prop :=
  (∀ i : Fin (n+3), IsUnit (frame x i)) ∧
    ∀ i j : Fin (n+3), i ≠ j → IsUnit (wedgeR (vectors x i) (vectors x j))

theorem unit_prod {ι : Type*} (J : Finset ι) (a : ι → S) (h : ∀i∈J, IsUnit (a i)) :
    IsUnit (∏ i ∈ J, a i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert j T nj ih =>
    rw [Finset.prod_insert nj]
    exact (h j (Finset.mem_insert_self _ _)).mul (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem good_aEval [Algebra ℂ S] (x : Ind n → S) (h : Good x) :
    IsUnit (aeval x (boundary n)) := by
  rw [eval_boundary]
  exact (unit_prod _ _ (fun i _ => h.1 i)).mul
    (unit_prod _ _ (fun i _ => h.2 _ _ i.property))

theorem good_universal (n : ℕ) : Good (coord n) := by
  have hu := IsLocalization.Away.algebraMap_isUnit (S:=Ring n) (boundary n)
  have h (a : Poly n) (e : a ∣ boundary n) : IsUnit (carrier n a) :=
    isUnit_of_dvd_unit ((carrier n).map_dvd e) hu
  constructor
  · intro i
    have hd : frame (X (R:=ℂ)) i ∣ boundary n := by
      apply dvd_mul_of_dvd_left
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact h _ hd
  · intro i j ne
    let t : Off n := ⟨(i,j),ne⟩
    have hd : wedgeR (vectors (X (R:=ℂ)) t.val.1) (vectors (X (R:=ℂ)) t.val.2) ∣ boundary n := by
      apply dvd_mul_of_dvd_right
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ t)
    simpa only [wedge_map,vectors_map,coord,Function.comp_def] using! h _ hd

theorem wedge_self (v : S × S) : wedgeR v v = 0 := by
  unfold wedgeR
  rw [mul_comm v.1 v.2,sub_self]

theorem wedge_scaled (c d : S) (v w : S × S) :
    wedgeR (c*v.1,c*v.2) (d*w.1,d*w.2) = c*d*wedgeR v w := by
  unfold wedgeR
  ring

structure Rect (S : Type*) where
  a : S
  b : S
  c : S
  d : S

def Rect.det (T : Rect S) := T.a*T.d - T.b*T.c
def Rect.apply (T : Rect S) (v : S × S) : S × S :=
  (T.a*v.1+T.b*v.2,T.c*v.1+T.d*v.2)

theorem Rect.wedge_apply (T : Rect S) (v w : S × S) :
    wedgeR (T.apply v) (T.apply w) = T.det*wedgeR v w := by
  unfold Rect.apply Rect.det wedgeR
  ring

def Rect.normalizer (a b c : S × S) : Rect S :=
  ⟨wedgeR c a * b.2, -wedgeR c a * b.1, wedgeR c b * a.2, -wedgeR c b * a.1⟩

theorem Rect.normalizer_apply (a b c v : S × S) :
    (Rect.normalizer a b c).apply v =
      (wedgeR c a * wedgeR v b, wedgeR c b * wedgeR v a) := by
  apply Prod.ext <;> simp only [Rect.normalizer,Rect.apply,wedgeR] <;> ring

theorem Rect.normalizer_det (a b c : S × S) :
    (Rect.normalizer a b c).det = wedgeR c a * wedgeR c b * wedgeR b a := by
  simp only [Rect.normalizer,Rect.det,wedgeR]
  ring

variable (x : Ind n → S) (g : Geo.Perm (n+3))

def normalizer : Rect S :=
  Rect.normalizer (vectors x (g 0)) (vectors x (g 1)) (vectors x (g 2))

def lifted (i : Fin (n+3)) : S × S := (normalizer x g).apply (vectors x (g i))

def pivot : Fin (n+3) → S := Fin.cases (lifted x g 0).1 (fun i => (lifted x g i.succ).2)

private theorem neq20 (n : ℕ) : (2:Fin (n+3)) ≠ 0 := by
  intro e
  have v := congrArg Fin.val e
  change 2 % (n+3) = 0 at v
  rw [Nat.mod_eq_of_lt (by omega : 2<n+3)] at v
  omega
private theorem neq21 (n : ℕ) : (2:Fin (n+3)) ≠ 1 := by
  intro e
  have v := congrArg Fin.val e
  change 2 % (n+3) = 1 % (n+3) at v
  rw [Nat.mod_eq_of_lt (by omega : 2<n+3), Nat.mod_eq_of_lt (by omega : 1<n+3)] at v
  omega
private theorem neq10 (n : ℕ) : (1:Fin (n+3)) ≠ 0 := by
  intro e
  have v := congrArg Fin.val e
  change 1 % (n+3) = 0 at v
  rw [Nat.mod_eq_of_lt (by omega : 1<n+3)] at v
  omega

theorem norm_unit (h : Good x) : IsUnit (normalizer x g).det := by
  rw [normalizer,Rect.normalizer_det]
  exact ((h.2 _ _ (g.injective.ne (neq20 n))).mul
    (h.2 _ _ (g.injective.ne (neq21 n)))).mul
    (h.2 _ _ (g.injective.ne (neq10 n)))

theorem pivot_unit (h : Good x) (i : Fin (n+3)) : IsUnit (pivot x g i) := by
  cases i using Fin.cases with
  | zero =>
    change IsUnit (lifted x g 0).1
    rw [lifted,normalizer,Rect.normalizer_apply]
    exact (h.2 _ _ (g.injective.ne (neq20 n))).mul
      (h.2 _ _ (g.injective.ne ((neq10 n).symm)))
  | succ i =>
    change IsUnit (lifted x g i.succ).2
    rw [lifted,normalizer,Rect.normalizer_apply]
    exact (h.2 _ _ (g.injective.ne (neq21 n))).mul
      (h.2 _ _ (g.injective.ne (Fin.succ_ne_zero i)))

def scale (h : Good x) (i : Fin (n+3)) : S := ((pivot_unit x g h i).unit⁻¹).val

theorem scale_mul_pivot (h : Good x) (i : Fin (n+3)) :
    scale x g h i * pivot x g i = 1 := by
  let u := (pivot_unit x g h i).unit
  exact (congrArg (fun z : S => u.inv*z) (pivot_unit x g h i).unit_spec).symm.trans
    (Units.inv_mul u)

theorem scale_unit (h : Good x) (i : Fin (n+3)) : IsUnit (scale x g h i) :=
  ((pivot_unit x g h i).unit⁻¹).isUnit

def fdensity (i : Fin (n+3)) : S := if i=0 then frame x i else -frame x i

def targetDensity (h : Good x) (i : Fin (n+3)) : S :=
  (scale x g h i)^2 * (normalizer x g).det * fdensity x (g i)

def changed (h : Good x) : Ind n → S :=
  Sum.elim
    (fun i => scale x g h i.succ.succ.succ * (lifted x g i.succ.succ.succ).1)
    (fun i => if i=0 then targetDensity x g h i else -targetDensity x g h i)

theorem lifted_infty : (lifted x g 0).2 = 0 := by
  simp [lifted,normalizer,Rect.normalizer_apply,wedge_self]

theorem lifted_zero : (lifted x g 1).1 = 0 := by
  simp [lifted,normalizer,Rect.normalizer_apply,wedge_self]

theorem lifted_one : (lifted x g 2).1 = (lifted x g 2).2 := by
  simp [lifted,normalizer,Rect.normalizer_apply,mul_comm]

theorem changed_vectors (h : Good x) (i : Fin (n+3)) :
    vectors (changed x g h) i =
      (scale x g h i * (lifted x g i).1,scale x g h i * (lifted x g i).2) := by
  cases i using Fin.cases with
  | zero =>
    exact Prod.ext (scale_mul_pivot x g h 0).symm (by simp [lifted_infty])
  | succ i =>
    apply Prod.ext
    · cases i using Fin.cases with
      | zero =>
        change 0 = scale x g h 1 * (lifted x g 1).1
        rw [lifted_zero,mul_zero]
      | succ j =>
        cases j using Fin.cases with
        | zero =>
          change 1 = scale x g h 2 * (lifted x g 2).1
          rw [lifted_one]
          exact (scale_mul_pivot x g h 2).symm
        | succ j => rfl
    · exact (scale_mul_pivot x g h i.succ).symm

theorem changed_density (h : Good x) (i : Fin (n+3)) :
    fdensity (changed x g h) i = targetDensity x g h i := by
  by_cases hi : i=0 <;> simp [fdensity,frame,changed,hi]

theorem good_changed (h : Good x) : Good (changed x g h) := by
  constructor
  · intro i
    have hu : IsUnit (fdensity x (g i)) := by
      by_cases hi : g i = 0
      · simpa [fdensity,hi] using! h.1 (g i)
      · rw [fdensity,ite_eq_right hi]
        exact (h.1 (g i)).neg
    have ht : IsUnit (targetDensity x g h i) :=
      (((scale_unit x g h i).pow _).mul (norm_unit x g h)).mul hu
    by_cases hi : i=0
    · simpa [frame,changed,hi] using! ht
    · simpa [frame,changed,hi] using! ht.neg
  · intro i j ne
    rw [changed_vectors,changed_vectors,wedge_scaled]
    change IsUnit (scale x g h i * scale x g h j *
      wedgeR ((normalizer x g).apply (vectors x (g i))) ((normalizer x g).apply (vectors x (g j))))
    rw [Rect.wedge_apply]
    exact ((scale_unit x g h i).mul (scale_unit x g h j)).mul
      ((norm_unit x g h).mul (h.2 _ _ (g.injective.ne ne)))

def pull (n : ℕ) (g : Geo.Perm (n+3)) : Ring n →ₐ[ℂ] Ring n :=
  extend (aeval (changed (coord n) g (good_universal n)))
    (good_aEval _ (good_changed _ _ _))

@[simp] theorem pull_coord (n : ℕ) (g : Geo.Perm (n+3)) (i : Ind n) :
    pull n g (coord n i) = changed (coord n) g (good_universal n) i := by
  rw [pull,extend_carrier,aeval_X]

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Coordinates
end

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Coordinates
open LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
set_option maxRecDepth 5150
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

section Map
variable {n : ℕ} {S T : Type*} [CommRing S] [CommRing T] (u : S →+* T)
  (x : Ind n → S) (g : Geo.Perm (n+3))

theorem det_map : u (normalizer x g).det = (normalizer (u ∘ x) g).det := by
  simp [normalizer,Rect.normalizer_det,wedge_map,vectors_map]

theorem lifted_map (i : Fin (n+3)) :
    Prod.map u u (lifted x g i) = lifted (u ∘ x) g i := by
  simp [lifted,normalizer,Rect.normalizer_apply,wedge_map,vectors_map]

theorem pivot_map (i : Fin (n+3)) :
    u (pivot x g i) = pivot (u ∘ x) g i := by
  cases i using Fin.cases
  · exact congrArg Prod.fst (lifted_map u x g 0)
  · exact congrArg Prod.snd (lifted_map u x g _)

theorem scale_map (h : Good x) (k : Good (u ∘ x)) (i : Fin (n+3)) :
    u (scale x g h i) = scale (u ∘ x) g k i := by
  have e := congrArg u (scale_mul_pivot x g h i)
  rw [map_mul,pivot_map,map_one] at e
  have a := scale_mul_pivot (u ∘ x) g k i
  calc
    _ = u (scale x g h i) * (scale (u ∘ x) g k i * pivot (u ∘ x) g i) := by rw [a,mul_one]
    _ = (u (scale x g h i) * pivot (u ∘ x) g i) * scale (u ∘ x) g k i := by ac_rfl
    _ = _ := by rw [e,one_mul]

theorem fdensity_map (i : Fin (n+3)) :
    u (fdensity x i) = fdensity (u ∘ x) i := by
  by_cases hi : i=0 <;> simp [fdensity,frame,hi]

theorem targetDensity_map (h : Good x) (k : Good (u ∘ x)) (i : Fin (n+3)) :
    u (targetDensity x g h i) = targetDensity (u ∘ x) g k i := by
  simp only [targetDensity,map_mul,map_pow,scale_map u x g h k,det_map,fdensity_map]

theorem changed_map (h : Good x) (k : Good (u ∘ x)) (i : Ind n) :
    u (changed x g h i) = changed (u ∘ x) g k i := by
  cases i with
  | inl i =>
    change u (scale x g h _ * (lifted x g _).1) = scale (u ∘ x) g k _ * (lifted (u ∘ x) g _).1
    rw [map_mul,scale_map u x g h k]
    exact congrArg (fun z : T => scale (u ∘ x) g k _ * z)
      (congrArg Prod.fst (lifted_map u x g _))
  | inr i =>
    by_cases hi : i=0 <;> simp [changed,hi,targetDensity_map u x g h k]
end Map

variable {n : ℕ}

def fromGood (x : Ind n → ℂ) (h : Good x) : F n :=
  (⟨positions x,(wedge_nonzero_iff x).mp (fun i j e => (h.2 i j e).ne_zero),rfl,rfl⟩,
    fun i => ⟨frame x i,(h.1 i).ne_zero⟩)

theorem readings_fromGood (x : Ind n → ℂ) (h : Good x) : readings (fromGood x h) = x := by
  funext i
  cases i <;> rfl

theorem good_readings (f : F n) : Good (readings f) :=
  ⟨fun i => isUnit_iff_ne_zero.mpr (f.2 i).property,
    fun i j e => isUnit_iff_ne_zero.mpr ((wedge_nonzero_iff (readings f)).mpr
      (show Function.Injective (positions (readings f)) by rw [readings_positions]; exact f.1.property.1) i j e)⟩

def canonical (f : F n) : HomFrames (n+3) :=
  (⟨vectors (readings f),fun i => by
      cases i using Fin.cases with
      | zero => simp
      | succ i => simp,
    fun i j e => (good_readings f |>.2 i j e).ne_zero⟩,
    fun i => ⟨fdensity (readings f) i,by
      change fdensity (readings f) i ≠ 0
      by_cases h : i=0
      · rw [fdensity,ite_eq_left h]
        exact (f.2 i).property
      · rw [fdensity,ite_eq_right h]
        exact neg_ne_zero.mpr (f.2 i).property⟩)

theorem canonical_finite (f : F n) (i : Fin (n+2)) :
    V (canonical f) i.succ = (f.1.val i,1) := by
  change (positions (readings f) i,1) = _
  rw [readings_positions]

theorem canonical_infty (f : F n) : V (canonical f) 0 = (1,0) := rfl

theorem canonical_density (f : F n) (i : Fin (n+3)) :
    density (canonical f) i = fdensity (readings f) i := rfl

theorem canonical_normalize (f : F n) :
    homNormalize (poleCover (n+3)) (canonical f) = f := by
  obtain ⟨p,hp⟩ := (Set.finite_range f.1.val).exists_notMem
  have e (i : Fin (n+2)) : (f.1.val i - p : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (fun ee => hp ⟨i,ee⟩)
  let M := Fractional.shift (-p)
  have hM : M.det ≠ 0 := by rw [show M.det = 1 from shift_det _]; exact one_ne_zero
  have hm (i : Fin (n+3)) : (M.linear (V (canonical f) i)).2 ≠ 0 := by
    cases i using Fin.cases with
    | zero => simp [canonical_infty,M,Fractional.shift,Fractional.linear]
    | succ i => simpa [canonical_finite,M,Fractional.shift,Fractional.linear,sub_eq_add_neg] using! e i
  let v : HomDomain (m:=n+3) M := ⟨canonical f,hm⟩
  let w : Params n := (⟨(f,p),fun i q => hp ⟨i,q.symm⟩⟩,0,⟨-1,neg_ne_zero.mpr one_ne_zero⟩)
  suffices q : read M hM v = affine w by
    rw [show homNormalize (poleCover (n+3)) (canonical f) = norm (read M hM v) from
      homNormalize_read _ M hM v, q]
    exact norm_affine w
  apply Prod.ext
  · apply Subtype.ext
    funext i
    change (M.linear (V (canonical f) i)).1 / (M.linear (V (canonical f) i)).2 = raw w i
    cases i using Fin.cases with
    | zero =>
      rw [canonical_infty]
      simp [M,Fractional.shift,Fractional.linear,raw,w]
    | succ i =>
      rw [canonical_finite]
      simp [M,Fractional.shift,Fractional.linear,raw,w,den,sub_eq_add_neg]
  · funext i
    apply Subtype.ext
    change -(M.det * density (canonical f) i) / (M.linear (V (canonical f) i)).2^2 =
      (rawFrame w i).val
    rw [show M.det=1 from shift_det _,one_mul,canonical_density]
    cases i using Fin.cases with
    | zero => simp [canonical_infty,fdensity,frame,readings,M,Fractional.shift,Fractional.linear,rawFrame,w]
    | succ i =>
      rw [canonical_finite]
      simp [fdensity,frame,readings,M,Fractional.shift,Fractional.linear,rawFrame,w,den,
        sub_eq_add_neg,div_eq_mul_inv,mul_comm]

theorem canonical_changed (f : F n) (g : Geo.Perm (n+3)) :
    Equivalent (relabelHom g (canonical f))
      (canonical (fromGood (changed (readings f) g (good_readings f))
        (good_changed _ _ _))) := by
  let h := good_readings f
  let x := readings f
  let M := normalizer x g
  let N : Fractional := ⟨M.a,M.b,M.c,M.d⟩
  let k := good_changed x g h
  let f' := fromGood (changed x g h) k
  have e : readings f' = changed x g h := readings_fromGood _ _
  refine ⟨N,(norm_unit x g h).ne_zero,fun i => (pivot_unit x g h i).unit⁻¹,?_,?_⟩
  · intro i
    change vectors (readings f') i = (scale x g h i) • M.apply (vectors x (g i))
    rw [e,changed_vectors]
    rfl
  · intro i
    change fdensity (readings f') i = (scale x g h i)^2 * M.det * fdensity x (g i)
    rw [e,changed_density]
    rfl

theorem move_formula (g : Geo.Perm (n+3)) (f : F n) :
    readings (move g f) = changed (readings f) g (good_readings f) := by
  let f' := fromGood (changed (readings f) g (good_readings f)) (good_changed _ _ _)
  have e := (homNormalize_iff (poleCover (n+3)) _ _).mpr (canonical_changed f g)
  rw [homNormalize_relabel, canonical_normalize, canonical_normalize] at e
  exact (congrArg readings e).trans (readings_fromGood _ _)

theorem eval_pull (g : Geo.Perm (n+3)) (f : F n) :
    (evalAt f).comp (pull n g) = evalAt (move g f) := by
  let u := (evalAt f).toRingHom
  have e : u ∘ coord n = readings f := funext (evalAt_coord f)
  apply algHom_ext
  intro i
  change evalAt f (pull n g (coord n i)) = _
  rw [pull_coord,evalAt_coord,move_formula]
  have q : ∀ h : Good (u ∘ coord n), changed (u ∘ coord n) g h i =
      changed (readings f) g (good_readings f) i := by
    rw [e]
    intro
    rfl
  let d : Good (u ∘ coord n) := e.symm ▸ good_readings f
  exact (changed_map u (coord n) g (good_universal n) d i).trans (q d)

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Coordinates
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Coordinates
open MvPolynomial Set Topology
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

variable {n : ℕ}

theorem boundary_ne_zero (n : ℕ) : boundary n ≠ 0 := by
  letI := framed_path n
  let f : F n := Classical.choice inferInstance
  intro e
  have h := readings_allowed f
  rw [e,map_zero] at h
  exact h rfl

theorem points_separate_zero (z : Ring n) (h : ∀ f : F n, evalAt f z = 0) : z=0 := by
  obtain ⟨k,b,e⟩ := IsLocalization.Away.surj (boundary n) z
  have bp : boundary n * b = 0 := by
    apply MvPolynomial.funext
    intro x
    change aeval x (boundary n * b) = aeval x 0
    rw [map_mul,map_zero]
    by_cases hx : aeval x (boundary n) = 0
    · rw [hx,zero_mul]
    · have w := (allowed x).mp hx
      let f : F n := (⟨positions x,w.1,rfl,rfl⟩,fun i => ⟨frame x i,w.2 i⟩)
      have hf : readings f = x := by funext i; cases i <;> rfl
      have eb := congrArg (evalAt f) e
      rw [map_mul,h,map_pow,zero_mul,evalAt_carrier,hf] at eb
      rw [← eb,mul_zero]
  have bz : b=0 := (mul_eq_zero.mp bp).resolve_left (boundary_ne_zero n)
  rw [bz,map_zero] at e
  have u : IsUnit (carrier n (boundary n)^k) :=
    (IsLocalization.Away.algebraMap_isUnit (S:=Ring n) (boundary n)).pow _
  exact (u.mul_left_inj.mp (e.trans (zero_mul _).symm))

theorem points_separate {z w : Ring n} (h : ∀ f : F n, evalAt f z = evalAt f w) : z=w :=
  sub_eq_zero.mp (points_separate_zero (z-w) (fun f => by rw [map_sub,h,sub_self]))

theorem pull_one (n : ℕ) : pull n 1 = AlgHom.id ℂ (Ring n) := by
  apply DFunLike.ext
  intro z
  apply points_separate
  intro f
  change ((evalAt f).comp (pull n 1)) z = evalAt f z
  rw [eval_pull,move_one]

theorem pull_mul (n : ℕ) (g h : Geo.Perm (n+3)) :
    pull n (g*h) = (pull n g).comp (pull n h) := by
  apply DFunLike.ext
  intro z
  apply points_separate
  intro f
  change ((evalAt f).comp (pull n (g*h))) z =
    (((evalAt f).comp (pull n g)).comp (pull n h)) z
  rw [eval_pull,move_mul,eval_pull,eval_pull]

def relabelAlg (n : ℕ) (g : Geo.Perm (n+3)) : Ring n ≃ₐ[ℂ] Ring n where
  __ := pull n g
  invFun := pull n g⁻¹
  left_inv z := by
    change ((pull n g⁻¹).comp (pull n g)) z = z
    rw [←pull_mul,inv_mul_cancel,pull_one]
    rfl
  right_inv z := by
    change ((pull n g).comp (pull n g⁻¹)) z = z
    rw [←pull_mul,mul_inv_cancel,pull_one]
    rfl

def action (n : ℕ) : Geo.Perm (n+3) →* (Ring n ≃ₐ[ℂ] Ring n) where
  toFun := relabelAlg n
  map_one' := by
    ext z
    change pull n 1 z=z
    rw [pull_one]
    rfl
  map_mul' g h := by
    apply DFunLike.ext
    intro z
    change pull n (g*h) z = ((pull n g).comp (pull n h)) z
    rw [pull_mul]

theorem action_on_points (n : ℕ) (g : Geo.Perm (n+3)) (f : F n) :
    (complexPoints n f).comp (action n g).toAlgHom = complexPoints n (move g f) := eval_pull g f

instance pointTopology (n : ℕ) : TopologicalSpace (Point n) :=
  TopologicalSpace.induced (fun u : Point n => fun z : Ring n => u z) inferInstance

theorem eval_continuous (z : Ring n) : Continuous (fun u : Point n => u z) :=
  (continuous_apply z).comp continuous_induced_dom

theorem readings_coordinate_cont (i : Ind n) : Continuous (fun f : F n => readings f i) := by
  cases i with
  | inl i =>
    change Continuous (fun f : F n => f.1.val i.succ.succ)
    exact (continuous_apply i.succ.succ).comp (continuous_subtypeVal.comp continuous_fst)
  | inr i =>
    change Continuous (fun f : F n => (f.2 i).val)
    exact continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd)

theorem reading_polynomial_cont (p : Poly n) :
    Continuous (fun f : F n => aeval (readings f) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [aeval_C,Algebra.algebraMap_self_apply] using!
      (continuous_const : Continuous (fun _ : F n => c))
  | add _ _ h k => simpa only [map_add] using! h.add k
  | mul_X _ i h => simpa only [map_mul,aeval_X] using! h.mul (readings_coordinate_cont i)

theorem reading_regular_cont (z : Ring n) : Continuous (fun f : F n => evalAt f z) := by
  obtain ⟨k,b,e⟩ := IsLocalization.Away.surj (boundary n) z
  have a (f : F n) :
      evalAt f z = aeval (readings f) b / (aeval (readings f) (boundary n))^k := by
    apply (eq_div_iff (pow_ne_zero _ (readings_allowed f))).mpr
    have eb := congrArg (evalAt f) e
    simpa only [map_mul,map_pow,evalAt_carrier] using! eb
  rw [show (fun f : F n => evalAt f z) = _ from funext a]
  exact (reading_polynomial_cont b).div₀ ((reading_polynomial_cont (boundary n)).pow _)
    (fun f => pow_ne_zero _ (readings_allowed f))

def complexHomeo (n : ℕ) : F n ≃ₜ Point n where
  toEquiv := complexPoints n
  continuous_toFun :=
    continuous_induced_rng.mpr (continuous_pi (fun z => reading_regular_cont z))
  continuous_invFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      change Continuous (fun u : Point n => positions (fun j => u (coord n j)) i)
      cases i using Fin.cases
      · exact continuous_const
      · rename_i i
        cases i using Fin.cases
        · exact continuous_const
        · exact eval_continuous _
    · apply continuous_pi
      intro i
      apply Continuous.subtype_mk
      exact eval_continuous (coord n (.inr i))

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Coordinates
end
