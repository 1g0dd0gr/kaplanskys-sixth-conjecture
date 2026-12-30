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

public import LeanK6.TensorNorms.Filtrations.Layout

@[expose] public section

attribute [local implicit_reducible]
  LeanK6.Power.Half.Double.Letter.tensor
  LeanK6.Flag.TensorSlots.State.contra
  LeanK6.Flag.TensorSlots.Layout.power

/-! Coordinate-free fibre of the coevaluation pullback as concrete matrices. -/
noncomputable section
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxRecDepth 6000
namespace LeanK6.Flag.TensorSlots
open LeanK6.Orthogonal LeanK6.Flag.TensorCut Module
open scoped TensorProduct
attribute [local instance] tpFinite
namespace Site
open Matrix Coev LeanK6.PartialTrace
variable {K P Q B : Type} [Field K] [Fintype P] [DecidableEq P]
    [Fintype B] [DecidableEq B] [Fintype Q] [DecidableEq Q]

def grid (K P Q : Type) [Field K] : (P × Q → K) ≃ₗ[K] Matrix P Q K where
  toFun a := Matrix.of fun i j => a (i,j)
  invFun a z := a z.1 z.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev Pair (K P Q : Type) [Field K] :=
  (K ⊗[K] (P → K)) ⊗[K] ((Q → K) ⊗[K] K)

def plain (K P Q : Type) [Field K] [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] :
    Pair K P Q ≃ₗ[K] Matrix P Q K :=
  (TensorProduct.congr (TensorProduct.lid K (P → K)) (TensorProduct.rid K (Q → K))).trans
    ((Cross.coord K P Q).trans (grid K P Q))

theorem plain_apply (a : K ⊗[K] (P → K)) (b : (Q → K) ⊗[K] K) (i : P) (j : Q) :
    plain K P Q (a ⊗ₜ[K] b) i j =
      TensorProduct.lid K _ a i * TensorProduct.rid K _ b j := by
  simp only [plain,LinearEquiv.trans_apply,TensorProduct.congr_tmul]
  exact Cross.coord_tmul _ _ _ _

def valAt (K : Type) [Field K] (i : P) (j : Q) : Matrix P Q K →ₗ[K] K where
  toFun m := m i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pre (Q : Type) (q : Matrix B P K) : Matrix P Q K →ₗ[K] Matrix B Q K where
  toFun m := q * m
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _

def post (Q : Type) (q : Matrix B P K) : Matrix Q B K →ₗ[K] Matrix Q P K where
  toFun m := m * q
  map_add' _ _ := Matrix.add_mul _ _ _
  map_smul' _ _ := Matrix.smul_mul _ _ _

theorem sliced_plain (x : Total K K K P) :
    sliced (TensorProduct.lid K K).toLinearMap x = plain K P P x := by
  ext i j
  have eq := sliced_eval (TensorProduct.lid K K).toLinearMap x (Pi.single j 1) (LinearMap.proj i)
  rw [LinearMap.proj_apply,mulVec_single_one,col_apply] at eq
  rw [eq]
  clear eq
  have dual (y : P → K) : (dualModel K P).symm y (Pi.single j 1) = y j := by
    rw [← dual_apply,LinearEquiv.apply_symm_apply]
  suffices (TensorProduct.lid K K).toLinearMap.comp (TensorProduct.map
      (takeLeft (LinearMap.proj i) K) (takeRight (dualModel K P) (Pi.single j 1) K)) =
      (valAt K i j).comp (plain K P P).toLinearMap from LinearMap.congr_fun this x
  apply TensorProduct.ext'
  intro a b
  · change TensorProduct.lid K K (TensorProduct.map
      (takeLeft (LinearMap.proj i) K) (takeRight (dualModel K P) (Pi.single j 1) K) (a ⊗ₜ[K] b)) =
      plain K P P (a ⊗ₜ[K] b) i j
    rw [plain_apply,TensorProduct.map_tmul]
    have l : takeLeft (LinearMap.proj i) K a = TensorProduct.lid K _ a i := by
      induction a using TensorProduct.inductionOn with
      | add x y h g => simp [h,g]
      | tmul z y => simp [takeLeft,mul_comm]
    have r : takeRight (dualModel K P) (Pi.single j 1) K b = TensorProduct.rid K _ b j := by
      induction b using TensorProduct.inductionOn with
      | add x y h g => simp [h,g]
      | tmul z y => simp [takeRight,dual,mul_comm]
    rw [l,r,TensorProduct.lid_tmul]; rfl

theorem mul_left (q : Matrix B P K) (x : Pair K P Q) :
    plain K B Q (TensorProduct.map (left q.mulVecLin K) LinearMap.id x) = q * plain K P Q x := by
  suffices (plain K B Q).toLinearMap.comp (TensorProduct.map (left q.mulVecLin K) LinearMap.id) =
      (pre Q q).comp (plain K P Q).toLinearMap from LinearMap.congr_fun this x
  apply TensorProduct.ext'
  intro a b
  · change plain K B Q (TensorProduct.map (left q.mulVecLin K) LinearMap.id (a ⊗ₜ[K] b)) =
      q * plain K P Q (a ⊗ₜ[K] b)
    have l : TensorProduct.lid K _ (left q.mulVecLin K a) = q *ᵥ TensorProduct.lid K _ a := by
      induction a using TensorProduct.inductionOn with
      | add _ _ h g => rw [map_add,map_add,map_add,h,g,Matrix.mulVec_add]
      | tmul => simp [left,Matrix.mulVec_smul]
    ext i j
    simp only [TensorProduct.map_tmul,LinearMap.id_apply,plain_apply,l,Matrix.mul_apply,
      Matrix.mulVec,dotProduct,Finset.sum_mul,mul_assoc]

theorem mul_right (q : Matrix B P K) (x : Pair K Q B) :
    plain K Q P (TensorProduct.map LinearMap.id
      (right (dualModel K P) (dualModel K B) q.mulVecLin K) x) = plain K Q B x * q := by
  suffices (plain K Q P).toLinearMap.comp (TensorProduct.map LinearMap.id
      (right (dualModel K P) (dualModel K B) q.mulVecLin K)) =
      (post Q q).comp (plain K Q B).toLinearMap from LinearMap.congr_fun this x
  apply TensorProduct.ext'
  intro a b
  · change plain K Q P (TensorProduct.map LinearMap.id
      (right (dualModel K P) (dualModel K B) q.mulVecLin K) (a ⊗ₜ[K] b)) =
      plain K Q B (a ⊗ₜ[K] b) * q
    have r : TensorProduct.rid K _ (right (dualModel K P) (dualModel K B) q.mulVecLin K b) =
        qᵀ *ᵥ TensorProduct.rid K _ b := by
      induction b using TensorProduct.inductionOn with
      | add _ _ h g => rw [map_add,map_add,map_add,h,g,Matrix.mulVec_add]
      | tmul => simp [right,dual_row,Matrix.mulVec_smul]
    ext i j
    simp only [TensorProduct.map_tmul,LinearMap.id_apply,plain_apply,r,Matrix.mul_apply,
      Matrix.mulVec,dotProduct,Finset.mul_sum,Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ => by ring

end Site
end LeanK6.Flag.TensorSlots

end

/-!
Characterization of the cut T and its functional ℓ by means of a linear section j with
qj = 1.
-/
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6000
namespace LeanK6.Flag.TensorSlots
open LeanK6.Orthogonal LeanK6.Flag.TensorCut Module
open scoped TensorProduct
attribute [local instance] tpFinite
namespace Site
open Matrix Coev LeanK6.PartialTrace
variable {K P Q B : Type} [Field K] [Fintype P] [DecidableEq P]
    [Fintype B] [DecidableEq B] [Fintype Q] [DecidableEq Q]
variable {q : Matrix B P K} {g : Matrix P B K}

def mat (x : Fiber q K K) := plain K P P (underlying q K K x)
theorem mat_coord [Nonempty B] (hg : q * g = 1) (x : Fiber q K K) (i j : P) :
    mat x i j = Cross.coord K P P ((site hg).j x) (i,j) := rfl

theorem value (x : Fiber q K K) : q * mat x = Factors.ell q x • q := by
  simpa only [mat,← sliced_plain,Factors.ell,LinearMap.comp_apply] using
    scalar (TensorProduct.lid K K).toLinearMap x

theorem output (hg : q * g = 1) (x : Fiber q K K) :
    ∃ d : Matrix P B K, mat x = d * q ∧ q * d = Factors.ell q x • 1 := by
  refine ⟨mat x * g,?_,?_⟩
  · apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    have h := kills (TensorProduct.lid K K).toLinearMap x
      (Pi.single i 1 - g *ᵥ (q *ᵥ Pi.single i 1)) (by
        rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,hg,Matrix.one_mulVec,sub_self])
    rw [sliced_plain,Matrix.mulVec_sub,sub_eq_zero] at h
    exact h
  · rw [← Matrix.mul_assoc,value,Matrix.smul_mul,hg]

theorem one (a : K) :
    plain K P P (ins K P K K ((TensorProduct.lid K K).symm a)) = a • 1 := by
  rw [← sliced_plain]
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [sliced_ins,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply,
    Matrix.smul_mulVec,Matrix.one_mulVec]

theorem left_eq (hg : q * g = 1) (x y : Pair K P P)
    (h : q * plain K P P x = q * plain K P P y) :
    leftOut q K K x = leftOut q K K y := by
  let a := left q.mulVecLin K
  let s := left g.mulVecLin K
  have hs (u) : a (s u) = u := by
    simp only [a,s,left,TensorProduct.map_map,LinearMap.id_comp,← Matrix.mulVecLin_mul,
      hg,Matrix.mulVecLin_one,TensorProduct.map_id,LinearMap.id_apply]
  let r := (LinearMap.ker a).mkQ.comp s
  have hr : r.comp a = (LinearMap.ker a).mkQ := by
    apply LinearMap.ext
    intro t
    apply sub_eq_zero.mp
    change (LinearMap.ker a).mkQ (s (a t)) - (LinearMap.ker a).mkQ t = 0
    rw [← map_sub]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [LinearMap.mem_ker,map_sub,hs,sub_self]
  have h' : TensorProduct.map a LinearMap.id x = TensorProduct.map a LinearMap.id y :=
    (plain K B P).injective ((mul_left q x).trans (h.trans (mul_left q y).symm))
  have e := congrArg (TensorProduct.map r LinearMap.id) h'
  simp only [TensorProduct.map_map,hr,LinearMap.id_comp] at e
  exact e

theorem input (hg : q * g = 1) (d : Matrix P B K) (a : K) (hd : q * d = a • 1) :
    ∃ z : Fiber q K K, mat z = d * q ∧ Factors.ell q z = a := by
  let t := (TensorProduct.lid K K).symm a
  let f := right (dualModel K P) (dualModel K B) q.mulVecLin K
  let u := (plain K P B).symm d
  let v := TensorProduct.map LinearMap.id f.rangeRestrict u
  have eq : rightIn q K K v = TensorProduct.map LinearMap.id f u := by
    unfold v rightIn subR
    rw [TensorProduct.map_map,LinearMap.id_comp]
    rfl
  have eh : plain K P P (rightIn q K K v) = d * q := by
    rw [eq,mul_right,LinearEquiv.apply_symm_apply]
  have hz : (t,v) ∈ Fiber q K K := by
    apply (insertionSpace_mem _ _ _ _).mpr
    apply left_eq hg
    change q * plain K P P (ins K P K K ((TensorProduct.lid K K).symm a)) =
      q * plain K P P (rightIn q K K v)
    rw [one,eh,← Matrix.mul_assoc,hd,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]
  exact ⟨⟨(t,v),hz⟩,eh,(TensorProduct.lid K K).apply_symm_apply a⟩

end Site
end LeanK6.Flag.TensorSlots

end

/-! Stability of operator matrices pulling back a scalar endomorphism. -/
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6000
namespace LeanK6.Flag.TensorSlots
open LeanK6.Orthogonal LeanK6.Flag.TensorCut Module
open scoped TensorProduct
attribute [local instance] tpFinite
namespace Site
open Matrix Coev LeanK6.PartialTrace
variable {K P Q B : Type} [Field K] [Fintype P] [DecidableEq P]
    [Fintype B] [DecidableEq B] [Fintype Q] [DecidableEq Q]
open LeanK6.GroundField LeanK6.Power.Half
open scoped Kronecker

theorem matrix_tensor (A B' : Matrix P P K) (z : Matrix P P K) (i j : P) :
    ((A ⊗ₖ B'ᵀ) *ᵥ fun x => z x.1 x.2) (i,j) = (A * z * B') i j := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,
    Matrix.kronecker_apply,Matrix.transpose_apply,Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {t : Table ι} {x : LeanK6.GroundField.Slot ι → K} (hx : Valid t x)
    (U : Action t K P) (C : Action t K B)

def adj (x : LeanK6.GroundField.Slot ι → K) (h : ι) (z : Matrix P B K) : Matrix P B K :=
  ∑ a, ∑ c, comul x h a c • (U.mat a * z * rev C (antipode x) c)

theorem matrix_adj (h : ι) (z : Matrix P P K) :
    combine U.mat (Duality.transposeDual U x) (comul x h) *ᵥ (fun v => z v.1 v.2) =
    fun p => adj U U x h z p.1 p.2 := by
  ext ⟨i,j⟩
  simp only [combine_apply,Duality.transposeDual,Matrix.sum_mulVec,Matrix.smul_mulVec,
    Finset.sum_apply,Pi.smul_apply,adj,Matrix.sum_apply,Matrix.smul_apply,matrix_tensor]

theorem adj_factors {q : Matrix B P K} (h : ι) (hq : State.good U C q) (d : Matrix P B K) :
    adj U U x h (d * q) = adj U C x h d * q := by
  have inter (i : ι) : q * rev U (antipode x) i = rev C (antipode x) i * q := by
    unfold State.good at hq
    simp only [rev,Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul,hq]
  simp only [adj,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_assoc,inter]

include hx in
theorem adj_scalar {q : Matrix B P K} (h : ι) (hq : State.good U C q) (d : Matrix P B K)
    (r₀ : K) (hd : q * d = r₀ • 1) :
    q * adj U C x h d = (counit x h * r₀) • 1 := by
  have he (a c : ι) : q * (U.mat a * d * rev C (antipode x) c) =
      r₀ • (C.mat a * rev C (antipode x) c) := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hq,Matrix.mul_assoc _ q d,hd,
      Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  rw [mul_comm,← smul_smul,← Duality.cancelR hx C h]
  simp only [adj,Matrix.mul_sum,Matrix.mul_smul,he,Finset.smul_sum,smul_comm r₀]

end Site
end LeanK6.Flag.TensorSlots

end

/-! Stable subobjects of tensor and sum words, before adding the exterior. -/
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6000
namespace LeanK6.Flag.TensorSlots
open LeanK6.Orthogonal LeanK6.Flag.TensorCut Module
open scoped TensorProduct
attribute [local instance] tpFinite
namespace Site
open Matrix LeanK6.GroundField LeanK6.Power.Half
open scoped Kronecker
variable {K P Q B : Type} [Field K] [Fintype P] [DecidableEq P]
    [Fintype B] [DecidableEq B] [Fintype Q] [DecidableEq Q]
    {V W Z : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z]
    {ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι} {x : LeanK6.GroundField.Slot ι → K}
    {U : Action t K P} {R : Action t K Q} {C : Action t K B}

def Stable (U : Action t K P) (i : V →ₗ[K] (P → K)) : Prop :=
  ∀ h z, U.mat h *ᵥ i z ∈ LinearMap.range i

variable {i : V →ₗ[K] (P → K)} {j : W →ₗ[K] (Q → K)}

theorem Stable.id (U : Action t K P) : Stable U LinearMap.id :=
  fun _ _ => ⟨_,rfl⟩

theorem Stable.post (h : Stable U i) (k : Matrix B P K) (hk : State.good U C k) :
    Stable C (k.mulVecLin.comp i) := by
  intro a z
  obtain ⟨w,hw⟩ := h a z
  refine ⟨w,?_⟩
  rw [LinearMap.comp_apply,hw,LinearMap.comp_apply,mulVecLin_apply,mulVecLin_apply,
    Matrix.mulVec_mulVec,hk,Matrix.mulVec_mulVec]

theorem Stable.pre (h : Stable U i) (e : Z ≃ₗ[K] V) :
    Stable U (i.comp e.toLinearMap) := by
  intro a z
  obtain ⟨w,hw⟩ := h a (e z)
  exact ⟨e.symm w,by rw [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,e.apply_symm_apply,hw]; rfl⟩

def boxed (i : V →ₗ[K] (P → K)) (j : W →ₗ[K] (Q → K)) :
    V ⊗[K] W →ₗ[K] (P × Q → K) :=
  (Cross.coord K _ _).toLinearMap.comp (TensorProduct.map i j)

theorem Stable.tensor (h : Stable U i) (k : Stable R j) (hx : Valid t x) :
    Stable (U.tensor hx R) (boxed i j) := by
  intro a z
  induction z using TensorProduct.inductionOn with
  | add _ _ f g => rw [map_add,Matrix.mulVec_add]; exact Submodule.add_mem _ f g
  | tmul v w =>
    change combine U.mat R.mat (comul x a) *ᵥ
      Cross.coord K _ _ (i v ⊗ₜ[K] j w) ∈ LinearMap.range (boxed i j)
    rw [combine_apply,Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun y _ => ?_
    rw [Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [Matrix.smul_mulVec,Regular.kronecker_vector]
    obtain ⟨l,hl⟩ := h y v
    obtain ⟨r,hr⟩ := k b w
    refine Submodule.smul_mem _ _ ⟨l ⊗ₜ[K] r,?_⟩
    rw [boxed,LinearMap.comp_apply,TensorProduct.map_tmul,hl,hr,LinearEquiv.coe_toLinearMap]

end Site
end LeanK6.Flag.TensorSlots

end

/-! The cut is a submodule, ℓ is an intertwiner, and the entire tensor
power is one submodule of one word. -/
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6000
namespace LeanK6.Flag.TensorSlots
open LeanK6.Orthogonal LeanK6.Flag.TensorCut Module
open scoped TensorProduct
attribute [local instance] tpFinite
namespace Site
open Matrix LeanK6.GroundField LeanK6.Power.Half LeanK6.TraceBounds.Center
open scoped Kronecker
variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} (b : Basis ι K H) (hb : Fits b t)
    (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (P : Double.Letter.{0} t (read b)) {B : Type} [Fintype B] [DecidableEq B]
    [Nonempty B] {q : Matrix B P.V K} {g : Matrix P.V B K}
    (C : Action t K B) (hq : State.good P.R C q) (hg : q * g = 1)
local notation "prod₀" => Double.Letter.tensor b hb (read_valid b hb)
local notation "dual₀" => State.contra b hb hs P
local notation "pw" => Layout.power b hb hs P

def oneStep : (site hg).U →ₗ[K] (P.V × P.V → K) :=
  (Cross.coord K P.V P.V).toLinearMap.comp (site hg).j

theorem oneStep_apply (z : Fiber q K K) :
    oneStep b P hg z = fun v => mat z v.1 v.2 := rfl

include hq in
theorem step_action (a : ι) (z : Fiber q K K) :
    ∃ y : Fiber q K K, oneStep b P hg y =
      (prod₀ P dual₀).R.mat a *ᵥ oneStep b P hg z ∧
      Factors.ell q y = counit (read b) a * Factors.ell q z := by
  obtain ⟨d,hd,hsc⟩ := output hg z
  obtain ⟨y,hy,he⟩ := input hg (adj P.R C (read b) a d) _
    (adj_scalar (read_valid b hb) P.R C a hq d _ hsc)
  refine ⟨y,?_,he⟩
  have hd' : (dual b hb P.R).mat = Duality.transposeDual P.R (read b) :=
    funext (dual_entry b hb P.R)
  change oneStep b P hg y =
    combine P.R.mat (dual b hb P.R).mat (comul (read b) a) *ᵥ oneStep b P hg z
  rw [oneStep_apply,oneStep_apply,hd',matrix_adj,hd,adj_factors P.R C a hq,hy]

include hq in
theorem stable_one : Stable (prod₀ P dual₀).R (oneStep b P hg) :=
  fun i x => by
    obtain ⟨y,hy,_⟩ := step_action b hb hs P C hq hg i x
    exact ⟨y,hy⟩

def embed (i : ℕ) : ((site hg).power i).U →ₗ[K] ((pw i).V → K) :=
  (Layout.powerChart b hb hs P (site hg) (Cross.coord K P.V P.V) i).toLinearMap.comp
    ((site hg).power i).j

theorem mono (i : ℕ) : Function.Injective (embed b hb hs P hg i) :=
  (Layout.powerChart b hb hs P (site hg) (Cross.coord K P.V P.V) i).injective.comp
    ((site hg).power i).mono

theorem plus (i : ℕ) :
    embed b hb hs P hg (i+1) = boxed (oneStep b P hg) (embed b hb hs P hg i) := by
  apply TensorProduct.ext'
  intro v w
  rfl

include hq in
theorem stable (i : ℕ) : Stable (pw i).R (embed b hb hs P hg i) := by
  induction i with
  | zero =>
    intro a z
    let f := Layout.powerChart b hb hs P (site hg) (Cross.coord K P.V P.V) 0
    exact ⟨f.symm _,f.apply_symm_apply _⟩
  | succ i ih =>
    rw [plus]
    exact (stable_one b hb hs P C hq hg).tensor ih (read_valid b hb)
end Site
end LeanK6.Flag.TensorSlots

end
