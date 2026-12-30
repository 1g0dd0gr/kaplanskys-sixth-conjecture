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

public import Mathlib.Tactic.LinearCombination
public import LeanK6.Rigidity.Cohomology.Sphere.SpecialCycles
public import LeanK6.Rigidity.Cohomology.Sphere.SpecialSigns
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! A small periodic perturbation makes the designated Gaussian pivot
nonzero throughout the loop. The determinant is restored in another row. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Special
open scoped unitInterval
open Matrix
set_option maxHeartbeats 900000

abbrev SLn (J : Type) [Fintype J] [DecidableEq J] := Matrix.SpecialLinearGroup J ℂ

theorem perturb_pivot {J : Type} [Fintype J] [DecidableEq J] (p : Cycle (SLn J))
    (i j : J) (ne : i ≠ j) :
    ∃ q : Cycle (SLn J), Nonempty (Cycle.Flow p q) ∧ ∀ t : I, (q.val t) i i ≠ 0 := by
  let m (t : I) : Matrix J J ℂ := (p.val t).val
  have hm : Continuous m := continuous_subtypeVal.comp p.val.continuous
  let a : C(I,ℂ) := ⟨fun t => m t i i, (continuous_apply i).comp ((continuous_apply i).comp hm)⟩
  have ends : a 0 = a 1 := congrArg (fun M : SLn J => M i i) p.property
  let c : C(I,ℂ) := ⟨fun t => ((m t).updateRow i (Pi.single i 1)).det,
    (hm.matrix_updateRow i continuous_const).matrix_det⟩
  let b := 1 + ‖c‖
  have bp : 0 < b := by dsimp [b]; positivity
  obtain ⟨g,ge,gn,close⟩ := complex_loop_zero_free a ends (inv_pos.mpr bp)
  let δ (z : I × I) : ℂ := Complex.ofReal z.1.val * (g z.2 - a z.2)
  have cδ : Continuous δ := by
    change Continuous (fun z : I × I => Complex.ofReal z.1.val * (g z.2 - a z.2))
    exact (Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)).mul
      ((g.continuous.comp continuous_snd).sub (a.continuous.comp continuous_snd))
  let W (z : I × I) := (m z.2).updateRow i (m z.2 i + δ z • (Pi.single i (1:ℂ) : J → ℂ))
  have hc : Continuous W := (hm.comp continuous_snd).matrix_updateRow i
    (((continuous_apply i).comp (hm.comp continuous_snd)).add (cδ.smul continuous_const))
  have ed (z : I × I) : (W z).det = 1 + δ z * c z.2 := by
    simp only [W,Matrix.det_updateRow_add,Matrix.det_updateRow_smul,Matrix.updateRow_eq_self]
    exact congrArg (· + δ z * c z.2) (p.val z.2).property
  have nd (z : I × I) : (W z).det ≠ 0 := by
    have le (x : I) : ‖c x‖ ≤ b := (c.norm_coe_le_norm x).trans (by dsimp [b]; linarith)
    have dz : ‖δ z‖ ≤ ‖g z.2 - a z.2‖ := by
      dsimp only [δ]
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg z.1.property.1]
      exact mul_le_of_le_one_left (norm_nonneg _) z.1.property.2
    have l : ‖δ z * c z.2‖ < 1 := calc
      _ ≤ ‖g z.2 - a z.2‖ * b := by
        rw [norm_mul]
        exact mul_le_mul dz (le _) (norm_nonneg _) (norm_nonneg _)
      _ < b⁻¹ * b := mul_lt_mul_of_pos_right (close _) bp
      _ = 1 := inv_mul_cancel₀ bp.ne'
    intro zz
    rw [ed] at zz
    have z1 : δ z * c z.2 = -1 := by linear_combination zz
    rw [z1,norm_neg,norm_one] at l
    exact (lt_irrefl _ l)
  let X (z : I × I) : SLn J :=
    ⟨(W z).updateRow j ((W z).det⁻¹ • W z j), by
      rw [Matrix.det_updateRow_smul,Matrix.updateRow_eq_self,inv_mul_cancel₀ (nd z)]⟩
  have cX : Continuous X := by
    apply Continuous.subtype_mk
    exact hc.matrix_updateRow j
      ((hc.matrix_det.inv₀ nd).smul ((continuous_apply j).comp hc))
  have loop (s : I) : X (s,0) = X (s,1) := by
    have me : m 0 = m 1 := congrArg Subtype.val p.property
    have he : W (s,0) = W (s,1) := by dsimp only [W,δ]; rw [me,ge,ends]
    exact Subtype.ext (by dsimp only [X]; rw [he])
  let q : Cycle (SLn J) :=
    ⟨⟨fun t => X (1,t),cX.comp (continuous_const.prodMk continuous_id)⟩,loop 1⟩
  have starts (t : I) : X (0,t) = p.val t := by
    have e : W (0,t) = m t := by simp [W,δ]
    apply Subtype.ext
    change (W (0,t)).updateRow j ((W (0,t)).det⁻¹ • W (0,t) j) = m t
    rw [e,show (m t).det = 1 from (p.val t).property,inv_one,one_smul,Matrix.updateRow_eq_self]
  refine ⟨q, ⟨{
    toFun := X
    continuous_toFun := cX
    map_zero_left := starts
    map_one_left := fun _ => rfl
    prop' := loop }⟩, ?_⟩
  intro t
  change ((W (1,t)).updateRow j ((W (1,t)).det⁻¹ • W (1,t) j)) i i ≠ 0
  rw [Matrix.updateRow_ne ne]
  have v : (W (1,t)) i i = g t := by
    have entry : m t i i = a t := rfl
    simp [W,δ,entry]
  rw [v]
  exact gn t

end LeanK6.PeriodMaps.Sphere.Geo.Special
end


/-! Block Gaussian elimination acts through a free loop homotopy,
with its pivot kept fixed and nonzero. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Special
open Matrix
open scoped unitInterval
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

abbrev Head := PUnit.{1}
abbrev Front (K : Type) := Head ⊕ K
abbrev head {K : Type} : Front K := Sum.inl PUnit.unit

variable {K : Type} [Fintype K] [DecidableEq K]

def lower (C : Matrix K Head ℂ) : SLn (Front K) :=
  ⟨Matrix.fromBlocks 1 0 C 1, by rw [Matrix.det_fromBlocks_zero₁₂]; simp⟩

def upper (B : Matrix Head K ℂ) : SLn (Front K) :=
  ⟨Matrix.fromBlocks 1 B 0 1, by rw [Matrix.det_fromBlocks_zero₂₁]; simp⟩

@[simp] theorem lower_zero : lower (0 : Matrix K Head ℂ) = 1 :=
  Subtype.ext Matrix.fromBlocks_one

@[simp] theorem upper_zero : upper (0 : Matrix Head K ℂ) = 1 :=
  Subtype.ext Matrix.fromBlocks_one

@[continuity, fun_prop] theorem lower_continuous : Continuous (lower : Matrix K Head ℂ → _) :=
  (continuous_const.matrix_fromBlocks continuous_const continuous_id continuous_const).subtype_mk _

@[continuity, fun_prop] theorem upper_continuous : Continuous (upper : Matrix Head K ℂ → _) :=
  (continuous_const.matrix_fromBlocks continuous_id continuous_const continuous_const).subtype_mk _

@[continuity, fun_prop] theorem oneCell_continuous : Continuous oneCell := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact continuous_id

theorem strip_blocks (a : ℂ) (na : a ≠ 0) (B : Matrix Head K ℂ)
    (C : Matrix K Head ℂ) (D : Matrix K K ℂ) :
    (lower (-(C * oneCell a⁻¹))).val * Matrix.fromBlocks (oneCell a) B C D *
      (upper (-(oneCell a⁻¹ * B))).val =
      Matrix.fromBlocks (oneCell a) 0 0 (D - C * oneCell a⁻¹ * B) := by
  have f : (oneCell a⁻¹ : Matrix Head Head ℂ) * oneCell a = 1 := by rw [oneCell_mul,inv_mul_cancel₀ na,oneCell_one]
  have g : (oneCell a : Matrix Head Head ℂ) * oneCell a⁻¹ = 1 := by rw [oneCell_mul,mul_inv_cancel₀ na,oneCell_one]
  change Matrix.fromBlocks 1 0 (-(C * oneCell a⁻¹)) 1 * Matrix.fromBlocks (oneCell a) B C D *
      Matrix.fromBlocks 1 (-(oneCell a⁻¹ * B)) 0 1 = _
  have h :
      Matrix.fromBlocks 1 0 (-(C * oneCell a⁻¹)) 1 * Matrix.fromBlocks (oneCell a) B C D =
        Matrix.fromBlocks (oneCell a) B 0 (D - C * oneCell a⁻¹ * B) := by
    simp only [Matrix.fromBlocks_multiply,Matrix.one_mul,Matrix.zero_mul,add_zero,
      Matrix.neg_mul,Matrix.mul_assoc,f,Matrix.mul_one,neg_add_cancel]
    rw [sub_eq_add_neg,add_comm]
  rw [h]
  simp only [Matrix.fromBlocks_multiply,Matrix.mul_one,Matrix.mul_zero,add_zero,
    Matrix.mul_neg,←Matrix.mul_assoc,g,Matrix.one_mul,neg_add_cancel,
    Matrix.zero_mul,neg_zero,zero_add]

def belowPivot (A : Matrix (Front K) (Front K) ℂ) : Matrix K Head ℂ :=
  -(A.toBlocks₂₁ * oneCell (A head head)⁻¹)

def rightPivot (A : Matrix (Front K) (Front K) ℂ) : Matrix Head K ℂ :=
  -(oneCell (A head head)⁻¹ * A.toBlocks₁₂)

abbrev BlockForm (A : Matrix (Front K) (Front K) ℂ) : Prop :=
  A = Matrix.fromBlocks (oneCell (A head head)) 0 0 A.toBlocks₂₂

theorem stripped (A : Matrix (Front K) (Front K) ℂ) (na : A head head ≠ 0) :
    let B := (lower (belowPivot A)).val * A * (upper (rightPivot A)).val
    BlockForm B ∧ B head head = A head head := by
  dsimp only
  have a11 : A.toBlocks₁₁ = oneCell (A head head) := by
    ext i j
    cases i
    cases j
    rfl
  have a : A = Matrix.fromBlocks (oneCell (A head head)) A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂ := by
    rw [←a11,Matrix.fromBlocks_toBlocks]
  have eq : (lower (belowPivot A)).val * A * (upper (rightPivot A)).val =
      Matrix.fromBlocks (oneCell (A head head)) 0 0
        (A.toBlocks₂₂ - A.toBlocks₂₁ * oneCell (A head head)⁻¹ * A.toBlocks₁₂) :=
    calc
      _ = (lower (belowPivot A)).val *
          Matrix.fromBlocks (oneCell (A head head)) A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂ *
          (upper (rightPivot A)).val :=
        congrArg (fun M => (lower (belowPivot A)).val * M * (upper (rightPivot A)).val) a
      _ = _ := strip_blocks _ na _ _ _
  rw [eq]
  exact ⟨rfl,rfl⟩

theorem gaussian (p : Cycle (SLn (Front K))) (nz : ∀ t : I, (p.val t) head head ≠ 0) :
    ∃ q : Cycle (SLn (Front K)), Nonempty (Cycle.Flow p q) ∧
      (∀t:I, BlockForm (q.val t).val) ∧ (∀t:I, (q.val t) head head ≠ 0) := by
  let A (t : I) : Matrix (Front K) (Front K) ℂ := (p.val t).val
  have hc : Continuous A := continuous_subtypeVal.comp p.val.continuous
  have ca : Continuous (fun t => (A t head head)⁻¹) :=
    ((continuous_apply head).comp ((continuous_apply head).comp hc)).inv₀ nz
  have cl : Continuous (fun t => belowPivot (A t)) := by
    exact ((hc.matrix_submatrix Sum.inr Sum.inl).matrix_mul (oneCell_continuous.comp ca)).neg
  have cr : Continuous (fun t => rightPivot (A t)) := by
    exact ((oneCell_continuous.comp ca).matrix_mul (hc.matrix_submatrix Sum.inl Sum.inr)).neg
  let L (u : I × I) := lower (Complex.ofReal u.1.val • belowPivot (A u.2))
  let R (u : I × I) := upper (Complex.ofReal u.1.val • rightPivot (A u.2))
  have factor : Continuous (fun z:I × I => Complex.ofReal z.1.val) :=
    Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)
  have cL : Continuous L := lower_continuous.comp (factor.smul (cl.comp continuous_snd))
  have cR : Continuous R := upper_continuous.comp (factor.smul (cr.comp continuous_snd))
  let W (u : I × I) := L u * p.val u.2 * R u
  have cW : Continuous W := (cL.mul (p.val.continuous.comp continuous_snd)).mul cR
  have eW (s : I) : W (s,0) = W (s,1) := by
    have e : A 0 = A 1 := congrArg Subtype.val p.property
    dsimp only [W,L,R]
    rw [e,p.property]
  let q : Cycle (SLn (Front K)) :=
    ⟨⟨fun t => W (1,t),cW.comp (continuous_const.prodMk continuous_id)⟩,eW 1⟩
  have endW (t : I) : (q.val t).val =
      (lower (belowPivot (A t))).val * A t * (upper (rightPivot (A t))).val := by
    change (W (1,t)).val = _
    simp [W,L,R,A]
  refine ⟨q, ⟨{
    toFun := W
    continuous_toFun := cW
    map_zero_left t := by simp [W,L,R]
    map_one_left := fun _ => rfl
    prop' := eW }⟩,fun t => ?_,fun t => ?_⟩
  · rw [endW]
    exact (stripped (A t) (nz t)).1
  · rw [endW,(stripped (A t) (nz t)).2]
    exact nz t

end LeanK6.PeriodMaps.Sphere.Geo.Special
end


/-! The scalar pivot is removed by four continuous elementary row
operations, leaving a loop in the smaller special linear group. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Special
open Matrix
open scoped unitInterval
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false

section Elementary
variable {J : Type} [Fintype J] [DecidableEq J]

def elementary (i j : J) (h : i ≠ j) (a : ℂ) : SLn J :=
  ⟨Matrix.transvection i j a,Matrix.det_transvection_of_ne i j h a⟩

@[simp] theorem elementary_zero (i j : J) (h : i ≠ j) :
    elementary i j h 0 = 1 := Subtype.ext (Matrix.transvection_zero i j)

@[continuity, fun_prop] theorem elementary_continuous (i j : J) (h : i ≠ j) :
    Continuous (elementary (J:=J) i j h) := by
  apply Continuous.subtype_mk
  change Continuous (fun a : ℂ => 1 + Matrix.single i j a)
  apply continuous_const.add
  apply continuous_pi
  intro r
  apply continuous_pi
  intro s
  by_cases hr : r = i <;> by_cases hs : s = j
  · subst r
    subst s
    simpa only [Matrix.single_apply_same] using! (continuous_id : Continuous (id : ℂ → ℂ))
  · simpa only [Matrix.single_apply_of_col_ne i r (Ne.symm hs)] using! (continuous_const : Continuous (fun _ : ℂ => (0:ℂ)))
  · simpa only [Matrix.single_apply_of_row_ne (Ne.symm hr) j s] using! (continuous_const : Continuous (fun _ : ℂ => (0:ℂ)))
  · simpa only [Matrix.single_apply_of_row_ne (Ne.symm hr) j s] using! (continuous_const : Continuous (fun _ : ℂ => (0:ℂ)))

def swing (i j : J) (h : i ≠ j) (a s : ℂ) : SLn J :=
  elementary i j h (s * (a - 1)) * elementary j i h.symm s *
    elementary i j h (s * (a⁻¹ - 1)) * elementary j i h.symm (s * (-a))

@[simp] theorem swing_zero (i j : J) (h : i ≠ j) (a : ℂ) : swing i j h a 0 = 1 := by
  simp [swing]

theorem swing_continuous {X : Type*} [TopologicalSpace X] (i j : J) (h : i ≠ j)
    (a s : X → ℂ) (ca : Continuous a) (cs : Continuous s) (na : ∀ x, a x ≠ 0) :
    Continuous (fun x => swing i j h (a x) (s x)) := by
  exact ((((elementary_continuous i j h).comp (cs.mul (ca.sub continuous_const))).mul
      ((elementary_continuous j i h.symm).comp cs)).mul
        ((elementary_continuous i j h).comp (cs.mul ((ca.inv₀ na).sub continuous_const)))).mul
          ((elementary_continuous j i h.symm).comp (cs.mul ca.neg))

theorem swing_apply (i j : J) (h : i ≠ j) (a : ℂ) (na : a ≠ 0)
    (M : Matrix J J ℂ) (r c : J) :
    ((swing i j h a 1).val * M) r c =
      if r = i then a * M r c else if r = j then a⁻¹ * M r c else M r c := by
  change (transvection i j (1 * (a-1)) * transvection j i (1:ℂ) *
    transvection i j (1 * (a⁻¹-1)) * transvection j i (1 * -a) * M : Matrix J J ℂ) r c = _
  by_cases r1 : r = i
  · subst r
    simp [Matrix.mul_assoc,h,h.symm]
    field_simp
    ring
  · by_cases r2 : r = j
    · subst r
      simp [Matrix.mul_assoc,h,h.symm]
      field_simp
      ring
    · simp [Matrix.mul_assoc,r1,r2]

end Elementary
section Compression
variable {K : Type} [Fintype K] [DecidableEq K]

def padded (M : SLn K) : SLn (Front K) :=
  ⟨Matrix.fromBlocks (1 : Matrix Head Head ℂ) 0 0 M.val,by
    rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul]
    exact M.property⟩

theorem padded_continuous : Continuous (padded : SLn K → SLn (Front K)) := by
  apply Continuous.subtype_mk
  exact continuous_const.matrix_fromBlocks continuous_const continuous_const continuous_subtypeVal

def padding : C(SLn K,SLn (Front K)) := ⟨padded,padded_continuous⟩

@[simp] theorem padding_one : padding (1 : SLn K) = 1 :=
  Subtype.ext Matrix.fromBlocks_one

theorem compressed (p : Cycle (SLn (Front K))) (k : K)
    (block : ∀t:I, BlockForm (p.val t).val) (nz : ∀t:I, (p.val t) head head ≠ 0) :
    ∃ q : Cycle (SLn K), Nonempty (Cycle.Flow p (Cycle.map padding q)) := by
  let j : Front K := Sum.inr k
  have ne : (head : Front K) ≠ j := by simp [j]
  let a (t : I) := (p.val t) head head
  have az (t) : a t ≠ 0 := nz t
  have cm : Continuous (fun t => (p.val t).val) := continuous_subtypeVal.comp p.val.continuous
  have ac : Continuous a := (continuous_apply head).comp ((continuous_apply head).comp cm)
  let W (u : I × I) : SLn (Front K) :=
    swing head j ne (a u.2)⁻¹ (Complex.ofReal u.1.val) * p.val u.2
  have cW : Continuous W :=
    (swing_continuous head j ne (fun u:I × I => (a u.2)⁻¹) (fun u => Complex.ofReal u.1.val)
      ((ac.inv₀ az).comp continuous_snd)
      (Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst))
      (fun u => inv_ne_zero (az u.2))).mul (p.val.continuous.comp continuous_snd)
  have eW (s : I) : W (s,0) = W (s,1) := by
    have e : a 0 = a 1 := congrArg (fun M : SLn (Front K) => M head head) p.property
    dsimp only [W]
    rw [e,p.property]
  have E (t : I) : (W (1,t)).val = Matrix.fromBlocks 1 0 0 (W (1,t)).val.toBlocks₂₂ := by
    have e (r c : Front K) : (W (1,t)).val r c =
        if r = head then (a t)⁻¹ * (p.val t) r c
        else if r = j then a t * (p.val t) r c else (p.val t) r c := by
      have H := swing_apply head j ne (a t)⁻¹ (inv_ne_zero (az t)) (p.val t).val r c
      have one : Complex.ofReal (1:I).val = 1 := rfl
      simpa only [W,one,inv_inv] using! H
    have upper0 (r : K) : (p.val t) head (Sum.inr r) = 0 := by
      exact congrArg (fun M : Matrix (Front K) (Front K) ℂ => M head (Sum.inr r)) (block t)
    have lower0 (r : K) : (p.val t) (Sum.inr r) head = 0 := by
      exact congrArg (fun M : Matrix (Front K) (Front K) ℂ => M (Sum.inr r) head) (block t)
    ext r c
    rcases r with ⟨r⟩ | r <;> rcases c with ⟨c⟩ | c
    · change (W (1,t)).val head head = 1
      rw [e,ite_eq_left rfl]
      exact inv_mul_cancel₀ (az t)
    · change (W (1,t)).val head (.inr c) = 0
      rw [e,ite_eq_left rfl,upper0,mul_zero]
    · change (W (1,t)).val (.inr r) head = 0
      simp [e,lower0]
    · rfl
  let B (t : I) : SLn K := ⟨(W (1,t)).val.toBlocks₂₂, by
    have det := congrArg Matrix.det (E t)
    rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,(W (1,t)).property] at det
    exact det.symm⟩
  have cB : Continuous B := by
    apply Continuous.subtype_mk
    exact ((continuous_subtypeVal.comp cW).comp
      (continuous_const.prodMk continuous_id)).matrix_submatrix Sum.inr Sum.inr
  let b : Cycle (SLn K) := ⟨⟨B,cB⟩,Subtype.ext (congrArg (fun m : SLn (Front K) => m.val.toBlocks₂₂) (eW 1))⟩
  refine ⟨b,⟨{
    toFun := W
    continuous_toFun := cW
    map_zero_left t := by simp [W]
    map_one_left t := Subtype.ext (by
      change (W (1,t)).val = Matrix.fromBlocks 1 0 0 (W (1,t)).val.toBlocks₂₂
      exact E t)
    prop' := eW }⟩⟩

end Compression
end LeanK6.PeriodMaps.Sphere.Geo.Special
end


/-! Gaussian elimination on a loop reduces the rank by one. This gives
simple connectivity for all finite-dimensional complex special linear groups. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Special
open Matrix
open scoped unitInterval
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false

section Reindex
variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

def reindexSL (e : J ≃ K) : C(SLn J,SLn K) :=
  ⟨fun A => ⟨A.val.submatrix e.symm e.symm,
      (Matrix.det_submatrix_equiv_self e.symm A.val).trans A.property⟩,
    (continuous_subtypeVal.matrix_submatrix _ _).subtype_mk _⟩

@[simp] theorem reindexSL_one (e : J ≃ K) : reindexSL e 1 = 1 := by
  apply Subtype.ext
  ext i j
  simp [reindexSL, Matrix.one_apply]

@[simp] theorem reindexSL_symm (e : J ≃ K) (B : SLn K) :
    reindexSL e (reindexSL e.symm B) = B := by
  apply Subtype.ext
  ext i j
  change B.val (e (e.symm i)) (e (e.symm j)) = B.val i j
  rw [e.apply_symm_apply,e.apply_symm_apply]

theorem reindexSL_cycles (e : J ≃ K)
    (h : ∀ f : Cycle (SLn J), Nonempty (Cycle.Flow f (Cycle.const 1))) :
    ∀ f : Cycle (SLn K), Nonempty (Cycle.Flow f (Cycle.const 1)) := by
  intro f
  obtain ⟨G⟩ := h (Cycle.map (reindexSL e.symm) f)
  have start : Cycle.map (reindexSL e) (Cycle.map (reindexSL e.symm) f) = f :=
    Subtype.ext (ContinuousMap.ext fun t => reindexSL_symm e (f.val t))
  have stop : Cycle.map (reindexSL e) (Cycle.const 1) = Cycle.const 1 :=
    Subtype.ext (ContinuousMap.ext fun _ => reindexSL_one e)
  exact ⟨Cycle.Flow.cast (Cycle.Flow.map (reindexSL e) G) start stop⟩

end Reindex

theorem front_cycles {K : Type} [Fintype K] [DecidableEq K] (k : K)
    (h : ∀ f : Cycle (SLn K), Nonempty (Cycle.Flow f (Cycle.const 1))) :
    ∀ f : Cycle (SLn (Front K)), Nonempty (Cycle.Flow f (Cycle.const 1)) := by
  intro f
  obtain ⟨p,⟨F⟩,good⟩ := perturb_pivot f head (Sum.inr k) (by simp)
  obtain ⟨q,⟨P⟩,form,good⟩ := gaussian p good
  obtain ⟨r,⟨Q⟩⟩ := compressed q k form good
  obtain ⟨G⟩ := h r
  have stop : Cycle.map (padding (K:=K)) (Cycle.const 1) = Cycle.const 1 :=
    Subtype.ext (ContinuousMap.ext fun _ => padding_one)
  exact ⟨F.trans (P.trans (Q.trans (Cycle.Flow.cast (Cycle.Flow.map padding G) rfl stop)))⟩

theorem cycles_of_subsingleton {X : Type*} [TopologicalSpace X] [Subsingleton X] [One X]
    (f : Cycle X) : Nonempty (Cycle.Flow f (Cycle.const 1)) := by
  have h : f = Cycle.const 1 := Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _)
  exact ⟨Cycle.Flow.cast (Cycle.Flow.refl f) rfl h⟩

theorem finite_cycles : ∀ n : ℕ, ∀ f : Cycle (SLn (Fin n)), Nonempty (Cycle.Flow f (Cycle.const 1))
  | 0 => cycles_of_subsingleton
  | 1 => cycles_of_subsingleton
  | n+2 =>
      let e : Front (Fin (n+1)) ≃ Fin (n+2) := Fintype.equivOfCardEq (by simp [Front]; omega)
      reindexSL_cycles e (front_cycles (0 : Fin (n+1)) (finite_cycles (n+1)))

theorem simply_connected (J : Type) [Fintype J] [DecidableEq J] :
    SimplyConnectedSpace (SLn J) :=
  Cycle.simply_connected_of_cycles
    (reindexSL_cycles (Fintype.equivFin J).symm (finite_cycles (Fintype.card J)))

theorem option_simply_connected (J : Type) [Fintype J] [DecidableEq J] :
    SimplyConnectedSpace (SL J) := simply_connected (Option J)

end LeanK6.PeriodMaps.Sphere.Geo.Special
end
