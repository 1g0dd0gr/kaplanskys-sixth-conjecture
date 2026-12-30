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

public import LeanK6.Divisibility.DiagonalObject.SurfaceSimpleBeta
public import LeanK6.Divisibility.TensorProducts.BasisIndex
public import LeanK6.Algebra.Splittings.Decomposition

@[expose] public section
noncomputable section
set_option maxRecDepth 5200
set_option maxHeartbeats 640000
namespace LeanK6.TraceBounds.Plank.SurfaceSummands
open Module Matrix HopfAlgebra LeanK6.RegularTrace
open LeanK6.GroundField LeanK6.Power.Half LeanK6.TraceBounds.Diagonal
open LeanK6.TraceBounds.External LeanK6.TraceBounds.Center
open scoped Matrix Kronecker TensorProduct DirectSum

variable {K H : Type} [Field K] [Ring H] [HopfAlgebra K H]
variable {n : ℕ} {d : Fin n → ℕ}
variable (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
variable (hs : Function.Involutive (antipode K (A := H)))

def antiLin : H ≃ₗ[K] H := {
  (antipode K (A:=H)) with invFun := antipode K, left_inv := hs, right_inv := hs }

def revIndex (d : Fin n → ℕ) : BlockIx d ≃ BlockIx d :=
  ⟨revIx,revIx,revIx_revIx,revIx_revIx⟩

def rightBasis := (b.reindex (revIndex d)).map (antiLin hs)

theorem rightBasis_apply (a : BlockIx d) :
    rightBasis b hs a = antipode K (b (revIx a)) := by
  rw [rightBasis,Basis.map_apply,Basis.reindex_apply]; rfl

theorem rightBasis_coord (a : BlockIx d) (x : H) :
    (rightBasis b hs).coord a x = b.coord (revIx a) (antipode K x) := by
  change (b.reindex (revIndex d)).repr (antipode K x) a = _
  exact (b.repr_reindex_apply ..)

include hb in
theorem right_fits : Fits (rightBasis b hs) (matrixTable d) := by
  constructor
  · intro a
    rw [rightBasis_coord,antipode_one,hb.1]
    simp [matrixTable,revIx,eq_comm]
  · intro a c z
    rw [rightBasis_coord,rightBasis_apply,rightBasis_apply,antipode_product,hs,hs,hb.2]
    congr 1
    simp only [matrixTable,revIx]
    split_ifs <;> simp_all [eq_comm, and_comm, and_left_comm] <;> grind

abbrev sizes (d : Fin n → ℕ) := tensorSizes d d
abbrev mulBasis := (b.tensorProduct (rightBasis b hs)).reindex (cellEquiv d).symm

include hb in
theorem mul_fits : Fits (mulBasis b hs) (matrixTable (sizes d)) :=
  reindex_fits d _ (times_fits b (rightBasis b hs) hb (right_fits b hb hs))

abbrev iL (s : Fin (n*n)) := (unprod s).1
abbrev iR (s : Fin (n*n)) := (unprod s).2
abbrev blockB (s : Fin (n*n)) :=
  (pb K d (iL s) (iR s)).reindex (splitCoord d s).symm

theorem units_pair (s : Fin (n*n)) (a : BlockIx (sizes d)) (r t : Fin (sizes d s)) :
    (arr (K:=K) (d:=d) (iL s) (cellEquiv d a).1 ⊗ₖ
     (arr (iR s) (revIx (cellEquiv d a).2))ᵀ) (splitCoord d s r) (splitCoord d s t) =
       (Split.scalarUnit K (sizes d) s).mat a r t := by
  rw [Matrix.kronecker_apply,Matrix.transpose_apply]
  simp only [arr,Split.scalar_unit_app]
  let x : BlockIx (sizes d) := ⟨s,r,t⟩
  have he (p : BlockIx d) (u v : Fin (d (iR s))) :
      revIx p = ⟨iR s,u,v⟩ ↔ p = ⟨iR s,v,u⟩ :=
    ⟨fun eq => congrArg revIx eq, fun eq => congrArg revIx eq⟩
  simp only [he]
  have hc : (cellEquiv d a).1 = (cellEquiv d x).1 ∧ (cellEquiv d a).2 = (cellEquiv d x).2 ↔ a = x :=
    Prod.ext_iff.symm.trans (cellEquiv d).injective.eq_iff
  change (if (cellEquiv d a).1 = (cellEquiv d x).1 then 1 else 0 : K) *
      (if (cellEquiv d a).2 = (cellEquiv d x).2 then 1 else 0 : K) =
       if a = x then 1 else 0
  split_ifs <;> simp_all

theorem pair_matrix_unit (s : Fin (n*n)) (a : BlockIx (sizes d)) :
    let z := cellEquiv d a
    LinearMap.toMatrix (blockB (K:=K) (d:=d) s) (blockB (K:=K) (d:=d) s)
       (pairAction b hb (iL s) (iR s) (b z.1) (rightBasis b hs z.2)) =
         (Split.scalarUnit K (sizes d) s).mat a := by
  intro z
  rw [rightBasis_apply]
  ext r t
  rw [LinearMap.toMatrix_apply]
  change ((pb K d (iL s) (iR s)).reindex (splitCoord d s).symm).repr
    (pairAction b hb (iL s) (iR s) (b z.1) (antipode K (b (revIx z.2)))
      (blockB (K:=K) (d:=d) s t)) r = _
  rw [Basis.repr_reindex_apply,blockB,Basis.reindex_apply]
  simpa only [LinearMap.toMatrix_apply,Equiv.symm_symm] using (congrArg (fun M => M (splitCoord d s r) (splitCoord d s t))
    (pairAction_matrix b hb hs (iL s) (iR s) z.1 (revIx z.2))).trans
      (units_pair s a r t)

variable {R : Type} [AddCommGroup R] [Module K R] {V : Type} [Fintype V] [DecidableEq V]
variable (e : Basis V K R) (A B : H →ₐ[K] End K R) (ab : ∀ a c, Commute (A a) (B c))

def prodRep := Algebra.TensorProduct.lift A B ab

def nativeR : Action (matrixTable (sizes d)) K V :=
  Double.Block.rep (mulBasis b hs) (mul_fits b hb hs)
    ((LinearMap.toMatrixAlgEquiv e).toAlgHom.comp (prodRep A B ab))

theorem nativeR_unit (a : BlockIx (sizes d)) :
    let z := cellEquiv d a
    (nativeR b hb hs e A B ab).mat a =
      LinearMap.toMatrix e e ((A (b z.1)).comp (B (rightBasis b hs z.2))) := by
  intro z
  change LinearMap.toMatrixAlgEquiv e
    (Algebra.TensorProduct.lift A B ab (mulBasis b hs a)) = _
  rw [mulBasis,Basis.reindex_apply,Basis.tensorProduct_apply,Algebra.TensorProduct.lift_tmul]
  rfl

theorem pair_comm (i j : Fin n) (a c : H) :
    Commute (actL b hb i j a) (actR b hb i j c) := by
  change (actL b hb i j a).comp (actR b hb i j c) = (actR b hb i j c).comp (actL b hb i j a)
  apply TensorProduct.ext'
  intro v η
  rfl

def pairRep (s : Fin (n*n)) :=
  prodRep (actL b hb (iL s) (iR s)) (actR b hb (iL s) (iR s)) (pair_comm b hb (iL s) (iR s))

theorem pairRep_tmul (s : Fin (n*n)) (a c : H) :
    pairRep b hb s (a ⊗ₜ[K] c) = pairAction b hb (iL s) (iR s) a c := by
  rw [pairRep,prodRep,Algebra.TensorProduct.lift_tmul]
  apply TensorProduct.ext'
  intro v η
  rfl

theorem pairRep_matrix (s : Fin (n*n)) (a : BlockIx (sizes d)) :
    LinearMap.toMatrix (blockB (K:=K) (d:=d) s) (blockB (K:=K) (d:=d) s)
      (pairRep b hb s (mulBasis b hs a)) = (Split.scalarUnit K (sizes d) s).mat a := by
  rw [mulBasis,Basis.reindex_apply,Basis.tensorProduct_apply,pairRep_tmul]
  exact pair_matrix_unit b hb hs s a

theorem nativeR_matrix (a : BlockIx (sizes d)) :
    LinearMap.toMatrix e e (prodRep A B ab (mulBasis b hs a)) =
      (nativeR b hb hs e A B ab).mat a := by
  rfl

theorem extend_intertwiner {X Y : Type} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (F : X →ₗ[K] Y) (T : H ⊗[K] H →ₐ[K] End K X) (U : H ⊗[K] H →ₐ[K] End K Y)
    (h : ∀ a, F.comp (T (mulBasis b hs a)) = (U (mulBasis b hs a)).comp F) (z : H ⊗[K] H) :
    F.comp (T z) = (U z).comp F := by
  let C := (LinearMap.llcomp K X X Y F).comp T.toLinearMap
  let D := ((LinearMap.llcomp K X Y Y).flip F).comp U.toLinearMap
  exact LinearMap.congr_fun ((mulBasis b hs).ext (f₁:=C) (f₂:=D) h) z

structure Resolution {R : Type} [AddCommGroup R] [Module K R]
    (A B : H →ₐ[K] End K R) where
  I : Type
  indices : Fintype I
  left : I → Fin n
  right : I → Fin n
  inc : (l : I) → pairTerm K d (left l) (right l) →ₗ[K] R
  cut : (l : I) → R →ₗ[K] pairTerm K d (left l) (right l)
  incoming : ∀ l a c, (inc l).comp (pairAction b hb (left l) (right l) a c) =
    ((A a).comp (B c)).comp (inc l)
  outgoing : ∀ l a c, (cut l).comp ((A a).comp (B c)) =
    (pairAction b hb (left l) (right l) a c).comp (cut l)
  total : letI := indices; (∑ l, (inc l).comp (cut l)) = LinearMap.id

variable [hd : ∀ i, NeZero (d i)]

/-- Reconstruction from rows and columns by the coordinate isomorphism of
`Split.Decomposition` for the given action and cuts. -/
theorem sum_via_original_split {q : ℕ} {s : Fin q → ℕ} [∀ t, NeZero (s t)]
    (T : Action (matrixTable s) K V) (D : ∀ t, Cut (T.pieces.E t)) :
    ∑ l : Labels T D, Center.col T D l * Center.row T D l = 1 := by
  have prod : ∑ l : Labels T D, Center.col T D l * Center.row T D l =
      Center.enter T D * Center.leave T D := by
    ext u v
    simp only [Matrix.sum_apply,Matrix.mul_apply,Center.col,Center.row,Center.enter,Center.leave,
      Matrix.of_apply,Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (c : Fin (D i).rank) (j : Fin (s i)) =>
        (T.pieces.packetFor D).inc ⟨i,j⟩ u c * (T.pieces.packetFor D).proj ⟨i,j⟩ c v)
  rw [prod]
  have he (x : V → K) : Center.enter T D *ᵥ (Center.leave T D *ᵥ x) = x :=
    (Center.coordinatesEquiv T D).apply_symm_apply x
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  change (Center.enter T D * Center.leave T D) *ᵥ x = (1:Matrix V V K) *ᵥ x
  rw [← Matrix.mulVec_mulVec,Matrix.one_mulVec,he]

def actualResolution : Resolution b hb A B := by
  letI hd' (s : Fin (n*n)) : NeZero (sizes d s) :=
    inferInstanceAs (NeZero (d (iL s) * d (iR s)))
  let T := nativeR b hb hs e A B ab
  let D := fun s => LeanK6.Power.Half.cut _ (T.pieces.idem s)
  let I := Labels T D
  let inc (l : I) := Matrix.toLin (blockB (K:=K) (d:=d) l.1) e (Center.col T D l)
  let cut (l : I) := Matrix.toLin e (blockB (K:=K) (d:=d) l.1) (Center.row T D l)
  let π := prodRep A B ab
  refine ⟨I,inferInstance,(fun l => iL l.1),(fun l => iR l.1),inc,cut,?_,?_,?_⟩
  · intro l a c
    have all (z : H ⊗[K] H) : (inc l).comp (pairRep b hb l.1 z) = (π z).comp (inc l) := by
      apply extend_intertwiner b hs
      intro t
      apply (LinearMap.toMatrix (blockB (K:=K) (d:=d) l.1) e).injective
      rw [LinearMap.toMatrix_comp _ (blockB (K:=K) (d:=d) l.1),
        LinearMap.toMatrix_comp _ e,pairRep_matrix b hb hs,nativeR_matrix b hb hs e A B ab]
      simpa only [inc,LinearMap.toMatrix_toLin] using Split.col_mem T D l t
    simpa only [pairRep_tmul,π,prodRep,Algebra.TensorProduct.lift_tmul,Module.End.mul_eq_comp] using all (a ⊗ₜ[K] c)
  · intro l a c
    have all (z : H ⊗[K] H) : (cut l).comp (π z) = (pairRep b hb l.1 z).comp (cut l) := by
      apply extend_intertwiner b hs
      intro t
      apply (LinearMap.toMatrix e (blockB (K:=K) (d:=d) l.1)).injective
      rw [LinearMap.toMatrix_comp _ e,LinearMap.toMatrix_comp _ (blockB (K:=K) (d:=d) l.1),
        pairRep_matrix b hb hs,nativeR_matrix b hb hs e A B ab]
      simpa only [cut,LinearMap.toMatrix_toLin] using Split.row_mem T D l t
    simpa only [pairRep_tmul,π,prodRep,Algebra.TensorProduct.lift_tmul,Module.End.mul_eq_comp] using all (a ⊗ₜ[K] c)
  · apply (LinearMap.toMatrix e e).injective
    rw [map_sum,LinearMap.toMatrix_id]
    have each (l : I) : LinearMap.toMatrix e e ((inc l).comp (cut l)) =
        Center.col T D l * Center.row T D l := by
      rw [LinearMap.toMatrix_comp _ (blockB (K:=K) (d:=d) l.1)]
      simp only [inc,cut,LinearMap.toMatrix_toLin]
    simp only [each]
    exact sum_via_original_split T D

omit hd in
theorem pairAction_comp (i j : Fin n) (a c : H) :
    pairAction b hb i j a c = (actL b hb i j a).comp (actR b hb i j c) := by
  apply TensorProduct.ext'
  intro v η
  rfl

theorem invariant_pull {X Y : Type} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (A₁ B₁ : H →ₐ[K] End K X) (A₂ B₂ : H →ₐ[K] End K Y)
    (u : X →ₗ[K] Y) (hu : ∀ a c, u.comp ((A₁ a).comp (B₁ c)) = ((A₂ a).comp (B₂ c)).comp u)
    (f : Dual K Y) (hf : Invariant A₂ B₂ f) : Invariant A₁ B₁ (f.comp u) := by
  rw [invariant_iff] at hf ⊢
  intro a v
  have L (x : H) : u.comp (A₁ x) = (A₂ x).comp u := by
    simpa only [map_one,Module.End.one_eq_id,LinearMap.comp_id] using hu x 1
  have R (x : H) : u.comp (B₁ x) = (B₂ x).comp u := by
    simpa only [map_one,Module.End.one_eq_id,LinearMap.id_comp] using hu 1 x
  change f (u (A₁ a v)) = f (u (B₁ (antipode K a) v))
  exact (congrArg f (LinearMap.congr_fun (L a) v)).trans
    ((hf a (u v)).trans (congrArg f (LinearMap.congr_fun (R (antipode K a)) v)).symm)

def WholeLift (g : R →ₗ[K] diagSum K d) : Prop :=
  ∀ a c, g.comp ((A a).comp (B c)) = (onSum b hb a c).comp g

theorem after_sum {I X Y Z : Type} [Fintype I] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module K X] [Module K Y] [Module K Z] (a : Y →ₗ[K] Z) (f : I → X →ₗ[K] Y) :
    a.comp (∑ l, f l) = ∑ l, a.comp (f l) := by
  ext v
  simp only [LinearMap.comp_apply,LinearMap.sum_apply,map_sum]

theorem sum_after {I X Y Z : Type} [Fintype I] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module K X] [Module K Y] [Module K Z] (f : I → Y →ₗ[K] Z) (a : X →ₗ[K] Y) :
    (∑ l, f l).comp a = ∑ l, (f l).comp a := by
  ext v
  simp only [LinearMap.comp_apply,LinearMap.sum_apply]

include e ab hs hd in
theorem general_beta_existsUnique (f : Dual K R) (hf : Invariant A B f) :
    ∃! g : R →ₗ[K] diagSum K d, WholeLift b hb A B g ∧
       ((LinearMap.applyₗ (R:=K) (1:H)).comp (sumIso b hs).toLinearMap).comp g = f := by
  let T := actualResolution b hb hs e A B ab
  letI : Fintype T.I := T.indices
  have fin (l : T.I) : Invariant (actL b hb (T.left l) (T.right l))
      (actR b hb (T.left l) (T.right l)) (f.comp (T.inc l)) := by
    apply invariant_pull _ _ A B _ _ f hf
    intro a c
    rw [← pairAction_comp,T.incoming]
  have simple (l : T.I) : ∃! g : pairTerm K d (T.left l) (T.right l) →ₗ[K] diagSum K d,
      SimpleLift b hb g ∧ ((LinearMap.applyₗ (R:=K) (1:H)).comp (sumIso b hs).toLinearMap).comp g = f.comp (T.inc l) := by
    let E := simpleBetaEquiv b hb hs (T.left l) (T.right l)
    let F : simpleForms b hb (T.left l) (T.right l) := ⟨f.comp (T.inc l),fin l⟩
    let Q := E.symm F
    have eq : E Q = F := E.apply_symm_apply F
    refine ⟨Q.val,⟨Q.property,?_⟩,?_⟩
    · exact (simpleBetaEquiv_apply b hb hs (T.left l) (T.right l) Q).symm.trans (congrArg Subtype.val eq)
    · rintro u ⟨hu,hw⟩
      let U : simpleLifts b hb (T.left l) (T.right l) := ⟨u,hu⟩
      suffices U = Q from congrArg Subtype.val this
      apply E.injective
      rw [eq]
      apply Subtype.ext
      exact (simpleBetaEquiv_apply b hb hs (T.left l) (T.right l) U).trans hw
  let g (l : T.I) := (simple l).exists.choose
  have hg (l : T.I) := (simple l).exists.choose_spec
  let β := (LinearMap.applyₗ (R:=K) (1:H)).comp (sumIso b hs).toLinearMap
  have bg (l : T.I) : β.comp (g l) = f.comp (T.inc l) := (hg l).2
  let F := ∑ l, (g l).comp (T.cut l)
  have ext_sum (u : R →ₗ[K] diagSum K d) :
      u = ∑ l, (u.comp (T.inc l)).comp (T.cut l) := by
    calc
      u = u.comp LinearMap.id := by simp
      _ = u.comp (∑ l, (T.inc l).comp (T.cut l)) := congrArg _ T.total.symm
      _ = _ := by
        apply LinearMap.ext; intro v
        simp only [LinearMap.comp_apply,LinearMap.sum_apply,map_sum]
  refine ⟨F,⟨?_,?_⟩,?_⟩
  · intro a c
    apply LinearMap.ext
    intro v
    change (∑ l, (g l).comp (T.cut l)) (A a (B c v)) =
      onSum b hb a c ((∑ l, (g l).comp (T.cut l)) v)
    simp only [LinearMap.sum_apply,map_sum,LinearMap.comp_apply]
    apply Finset.sum_congr rfl
    intro l _
    have ep : T.cut l (A a (B c v)) = pairAction b hb (T.left l) (T.right l) a c (T.cut l v) :=
      LinearMap.congr_fun (T.outgoing l a c) v
    rw [ep]
    exact LinearMap.congr_fun ((hg l).1 a c) (T.cut l v)
  · apply LinearMap.ext
    intro v
    change β ((∑ l, (g l).comp (T.cut l)) v) = f v
    simp only [LinearMap.sum_apply,map_sum,LinearMap.comp_apply]
    have bgl (l : T.I) (x : pairTerm K d (T.left l) (T.right l)) : β (g l x) = f (T.inc l x) :=
      LinearMap.congr_fun (bg l) x
    simp only [bgl,←map_sum]
    exact congrArg f (by simpa only [LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.id_apply] using
      LinearMap.congr_fun T.total v)
  · rintro L ⟨hL,eq⟩
    rw [ext_sum L]
    apply Finset.sum_congr rfl
    intro l _
    have u : L.comp (T.inc l) = g l := (simple l).unique ⟨?_,?_⟩ (hg l)
    · rw [u]
    · intro a c
      rw [LinearMap.comp_assoc,T.incoming,← LinearMap.comp_assoc,hL,LinearMap.comp_assoc]
    · change β.comp (L.comp (T.inc l)) = _
      rw [← LinearMap.comp_assoc,show β.comp L = f from eq]

include e ab hs hd in
theorem whole_form (g : R →ₗ[K] diagSum K d) (hg : WholeLift b hb A B g) :
    Invariant A B ((litBeta K d).comp g) := by
  let T := actualResolution b hb hs e A B ab
  letI := T.indices
  let f := (litBeta K d).comp g
  have h (l : T.I) : Invariant A B ((f.comp (T.inc l)).comp (T.cut l)) := by
    have hgi : SimpleLift b hb (g.comp (T.inc l)) := by
      intro a c
      rw [LinearMap.comp_assoc,T.incoming,← LinearMap.comp_assoc,hg,LinearMap.comp_assoc]
    have hi := lift_form b hb hs (T.left l) (T.right l) _ hgi
    apply invariant_pull A B (actL b hb (T.left l) (T.right l))
        (actR b hb (T.left l) (T.right l)) _ _ _ hi
    intro a c
    rw [T.outgoing,pairAction_comp]
  have he : (∑ l, (f.comp (T.inc l)).comp (T.cut l)) = f := by
    calc
      _ = f.comp (∑ l, (T.inc l).comp (T.cut l)) := by
        apply LinearMap.ext; intro v
        simp only [LinearMap.comp_apply,LinearMap.sum_apply,map_sum]
      _ = f := by rw [T.total,LinearMap.comp_id]
  change Invariant A B f
  rw [← he]
  intro a v
  simp only [LinearMap.sum_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => h l a v

def wholeLifts : Submodule K (R →ₗ[K] diagSum K d) where
  carrier := {g | WholeLift b hb A B g}
  zero_mem' := fun a c => by simp
  add_mem' := fun {x y} hx hy a c => by rw [LinearMap.add_comp,LinearMap.comp_add,hx,hy]
  smul_mem' := fun c x hx a z => by rw [LinearMap.smul_comp,LinearMap.comp_smul,hx]

def wholeForms : Submodule K (Dual K R) where
  carrier := {f | Invariant A B f}
  zero_mem' := fun a v => by simp
  add_mem' := fun {x y} hx hy a v => by simp [LinearMap.add_apply,hx a v,hy a v,mul_add]
  smul_mem' := fun c x hx a v => by
    simp only [LinearMap.smul_apply,smul_eq_mul]
    rw [hx a v]; ring

include e ab hs hd in
def generalBetaEquiv : wholeLifts b hb A B ≃ₗ[K] wholeForms A B := by
  let m : wholeLifts b hb A B →ₗ[K] wholeForms A B := {
    toFun := fun g => ⟨(litBeta K d).comp g.val,whole_form b hb hs e A B ab g.val g.property⟩
    map_add' := fun x y => Subtype.ext (LinearMap.comp_add ..)
    map_smul' := fun c x => Subtype.ext (LinearMap.comp_smul ..) }
  apply LinearEquiv.ofBijective m
  constructor
  · intro g h e'
    have eq : (litBeta K d).comp g.val = (litBeta K d).comp h.val := congrArg Subtype.val e'
    have u := general_beta_existsUnique b hb hs e A B ab ((litBeta K d).comp g.val)
      (whole_form b hb hs e A B ab g.val g.property)
    rw [beta_sum b hb hs] at u
    exact Subtype.ext (u.unique ⟨g.property,rfl⟩ ⟨h.property,eq.symm⟩)
  · intro f
    obtain ⟨g,⟨hg,he⟩,_⟩ := general_beta_existsUnique b hb hs e A B ab f.val f.property
    rw [beta_sum b hb hs] at he
    exact ⟨⟨g,hg⟩,Subtype.ext he⟩

theorem generalBetaEquiv_apply (g : wholeLifts b hb A B) :
    (generalBetaEquiv b hb hs e A B ab g).val =
      ((LinearMap.applyₗ (R:=K) (1:H)).comp (sumIso b hs).toLinearMap).comp g.val := by
  rw [beta_sum b hb hs]; rfl

end LeanK6.TraceBounds.Plank.SurfaceSummands
end
