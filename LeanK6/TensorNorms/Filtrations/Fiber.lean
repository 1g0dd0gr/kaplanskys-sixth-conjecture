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

public import LeanK6.TensorNorms.Filtrations.Representatives
public import LeanK6.TensorNorms.Filtrations.Subquotients

@[expose] public section

/-!
# Exterior tensor factors and the coevaluation pullback (§6.2)

The pullback is compatible with arbitrary linear maps on both exterior factors.
Successive insertions therefore use a single T.
-/

noncomputable section
namespace LeanK6.Flag.TensorSlots.Factors
open LeanK6.Orthogonal Module Coev TensorProduct
open scoped TensorProduct
variable {K L R M N U V P B : Type} [Field K]
    [AddCommGroup L] [Module K L] [AddCommGroup R] [Module K R]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
    (q : Matrix B P K)

abbrev S (q : Matrix B P K) (R : Type) [AddCommGroup R] [Module K R] :=
  s (dualModel K P) (dualModel K B) q.mulVecLin R

def extend (a : L →ₗ[K] M) (b : R →ₗ[K] N) : Total K L R P →ₗ[K] Total K M N P :=
  TensorProduct.map (TensorProduct.map a LinearMap.id) (TensorProduct.map LinearMap.id b)

def extendS (b : R →ₗ[K] N) : S q R →ₗ[K] S q N :=
  ((TensorProduct.map LinearMap.id b).comp (S q R).subtype).codRestrict (S q N) (by
    rintro ⟨_,⟨x,rfl⟩⟩
    refine ⟨TensorProduct.map LinearMap.id b x,?_⟩
    simp only [right,LinearMap.comp_apply,Submodule.subtype_apply,TensorProduct.map_map,
      LinearMap.comp_id,LinearMap.id_comp])

def sub (a : L →ₗ[K] M) (b : R →ₗ[K] N) :
    (L ⊗[K] (P → K)) ⊗[K] S q R →ₗ[K] (M ⊗[K] (P → K)) ⊗[K] S q N :=
  TensorProduct.map (TensorProduct.map a LinearMap.id) (extendS q b)

theorem natural (a : L →ₗ[K] M) (b : R →ₗ[K] N) (x : L ⊗[K] R) :
    extend a b (ins K P L R x) = ins K P M N (TensorProduct.map a b x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h k => rw [map_add,map_add,map_add,map_add,h,k]
  | tmul x y => simp only [ins,insert_pure,extend,map_sum,TensorProduct.map_tmul,LinearMap.id_apply]

theorem image_sub (a : L →ₗ[K] M) (b : R →ₗ[K] N)
    (x : (L ⊗[K] (P → K)) ⊗[K] S q R) :
    rightIn q M N (sub q a b x) = extend a b (rightIn q L R x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h k => rw [map_add,map_add,map_add,map_add,h,k]
  | tmul x y =>
    simp only [sub,rightIn,TensorCut.subR,extend,TensorProduct.map_tmul,LinearMap.id_apply]
    rfl

omit [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem outlet (a : L →ₗ[K] M) (b : R →ₗ[K] N)
    {x y : Total K L R P} (h : leftOut q L R x = leftOut q L R y) :
    leftOut q M N (extend a b x) = leftOut q M N (extend a b y) := by
  let F := TensorProduct.map a (LinearMap.id (M := P → K))
  let G := (k q.mulVecLin M).mkQ
  have ker : k q.mulVecLin L ≤ LinearMap.ker (G.comp F) := by
    intro z hz
    rw [LinearMap.mem_ker,LinearMap.comp_apply]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [k,LinearMap.mem_ker] at hz ⊢
    have he := congrArg (TensorProduct.map a (LinearMap.id (M := B → K))) hz
    simpa only [F,left,TensorProduct.map_map,LinearMap.comp_id,LinearMap.id_comp,map_zero] using he
  let D := (k q.mulVecLin L).liftQ (G.comp F) ker
  have hh := congrArg (TensorProduct.map D (TensorProduct.map LinearMap.id b)) h
  have hd : D.comp (k q.mulVecLin L).mkQ = G.comp F := (k q.mulVecLin L).liftQ_mkQ _ _
  simp only [leftOut,TensorCut.outL,TensorProduct.map_map,LinearMap.comp_id,hd] at hh
  simp only [leftOut,TensorCut.outL,extend,TensorProduct.map_map]
  exact hh

/-- Functoriality of the coevaluation pullback. -/
def carry (a : L →ₗ[K] M) (b : R →ₗ[K] N) : Fiber q L R →ₗ[K] Fiber q M N :=
  (((TensorProduct.map a b).prodMap (sub q a b)).comp
    (Fiber q L R).subtype).codRestrict (Fiber q M N) (by
      intro z
      apply (insertionSpace_mem _ _ _ _).mpr
      change leftOut q M N (ins K P M N (TensorProduct.map a b z.val.1)) =
        leftOut q M N (rightIn q M N (sub q a b z.val.2))
      rw [← natural,image_sub]
      exact outlet q a b ((insertionSpace_mem _ _ _ _).mp z.property))

theorem drop_carry (a : L →ₗ[K] M) (b : R →ₗ[K] N) (x : Fiber q L R) :
    drop q M N (carry q a b x) = TensorProduct.map a b (drop q L R x) := rfl

theorem view_carry (a : L →ₗ[K] M) (b : R →ₗ[K] N) (x : Fiber q L R) :
    underlying q M N (carry q a b x) = extend a b (underlying q L R x) :=
  image_sub q a b x.val.2

theorem ext {x y : Fiber q L R}
    (h : drop q L R x = drop q L R y)
    (g : underlying q L R x = underlying q L R y) : x = y := by
  apply Subtype.ext
  have inj := Xi.right_injective (K := K) (V := L ⊗[K] (P → K))
    (W := (P → K) ⊗[K] R) (Z := ↥(S q R)) (S q R).subtype (Submodule.subtype_injective _)
  change Function.Injective (rightIn q L R) at inj
  exact Prod.ext h (inj (show rightIn q L R x.val.2 = rightIn q L R y.val.2 from g))

theorem carry_id (x : Fiber q L R) :
    carry q LinearMap.id LinearMap.id x = x := by
  apply ext
  · rw [drop_carry,TensorProduct.map_id,LinearMap.id_apply]
  · simp only [view_carry,extend,TensorProduct.map_id,LinearMap.id_apply]

theorem carry_comp (a : L →ₗ[K] M) (b : R →ₗ[K] N) (c : M →ₗ[K] U)
    (d : N →ₗ[K] V) (x : Fiber q L R) :
    carry q c d (carry q a b x) = carry q (c.comp a) (d.comp b) x := by
  apply ext
  · rw [drop_carry,drop_carry,drop_carry,TensorProduct.map_map]
  · simp only [view_carry,extend,TensorProduct.map_map]
    simp only [← TensorProduct.map_comp]
    rfl

/-- Simultaneous bilinearity gives functoriality also for sums of
elementary exterior maps. -/
def action : (L →ₗ[K] M) →ₗ[K] (R →ₗ[K] N) →ₗ[K] Fiber q L R →ₗ[K] Fiber q M N :=
  LinearMap.mk₂ K (carry q)
    (by
      intro a a' b
      apply LinearMap.ext
      intro x
      apply ext <;> simp only [LinearMap.add_apply,map_add,drop_carry,view_carry,
        extend,TensorProduct.map_add_left])
    (by
      intro c a b
      apply LinearMap.ext
      intro x
      apply ext <;> simp only [LinearMap.smul_apply,map_smul,drop_carry,view_carry,
        extend,TensorProduct.map_smul_left])
    (by
      intro a b b'
      apply LinearMap.ext
      intro x
      apply ext <;> simp only [LinearMap.add_apply,map_add,drop_carry,view_carry,
        extend,TensorProduct.map_add_right])
    (by
      intro c a b
      apply LinearMap.ext
      intro x
      apply ext <;> simp only [LinearMap.smul_apply,map_smul,drop_carry,view_carry,
        extend,TensorProduct.map_smul_right])

theorem action_apply (a : L →ₗ[K] M) (b : R →ₗ[K] N) :
    action q a b = carry q a b := rfl

abbrev point (K : Type) [Field K] (L : Type) [AddCommGroup L] [Module K L] :
    L →ₗ[K] K →ₗ[K] L := LinearMap.smulRightₗ LinearMap.id

theorem point_apply (l : L) (x : K) : point K L l x = x • l := rfl

/-- Place a single copy of T in arbitrary exterior tensor factors. -/
def place (L R : Type) [AddCommGroup L] [Module K L] [AddCommGroup R] [Module K R] :
    (L ⊗[K] R) ⊗[K] Fiber q K K →ₗ[K] Fiber q L R :=
  TensorProduct.lift (TensorProduct.lift ((((action q).comp (point K L)).flip.comp
    (point K R)).flip))

theorem place_pure (l : L) (r : R) (x : Fiber q K K) :
    place q L R ((l ⊗ₜ[K] r) ⊗ₜ[K] x) = carry q (point K L l) (point K R r) x := by
  rw [place,TensorProduct.lift.tmul,TensorProduct.lift.tmul]
  rfl

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : Basis ι K L) (d : Basis κ K R)

def unpack : Fiber q L R →ₗ[K] (L ⊗[K] R) ⊗[K] Fiber q K K :=
  ∑ i, ∑ j, (TensorProduct.mk K _ _ (b i ⊗ₜ[K] d j)).comp
    (carry q (b.dualBasis i) (d.dualBasis j))

theorem unpack_apply (x : Fiber q L R) :
    unpack q b d x = ∑ i, ∑ j, (b i ⊗ₜ[K] d j) ⊗ₜ[K]
      carry q (b.dualBasis i) (d.dualBasis j) x := by
  simp only [unpack,LinearMap.sum_apply,LinearMap.comp_apply,TensorProduct.mk_apply]

theorem diagonal : ∑ i, (point K L (b i)).comp (b.dualBasis i) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.sum_apply,LinearMap.comp_apply,point_apply,
    Basis.dualBasis_apply,LinearMap.id_apply,b.sum_repr]

theorem place_unpack (x : Fiber q L R) : place q L R (unpack q b d x) = x := by
  rw [unpack_apply]
  simp only [map_sum,place_pure,carry_comp]
  simp only [← action_apply,← LinearMap.sum_apply,← map_sum,diagonal]
  exact carry_id q x

theorem point_comp (φ : Dual K L) (l : L) :
    φ.comp (point K L l) = φ l • LinearMap.id := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply,point_apply,map_smul,LinearMap.smul_apply,LinearMap.id_apply,
    smul_eq_mul,smul_eq_mul,mul_comm]

theorem bilinear_smul {M N : Type} [AddCommMonoid M] [Module K M]
    [AddCommMonoid N] [Module K N] (F : L →ₗ[K] R →ₗ[K] M →ₗ[K] N)
    (l : L) (r : R) (m : M) (a b : K) :
    F (a • l) (b • r) m = a • b • F l r m := by
  rw [map_smul,LinearMap.smul_apply,map_smul,LinearMap.smul_apply,LinearMap.smul_apply]
  exact smul_comm _ _ _

theorem recompose {M : Type} [AddCommMonoid M] [Module K M] (l : L) (r : R) (m : M) :
    (∑ i, ∑ j, (b i ⊗ₜ[K] d j) ⊗ₜ[K] (b.dualBasis i l • d.dualBasis j r • m)) =
      (l ⊗ₜ[K] r) ⊗ₜ[K] m := by
  conv_rhs => rw [← b.sum_repr l,← d.sum_repr r]
  rw [TensorProduct.sum_tmul,TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.tmul_sum,TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Basis.dualBasis_apply,Basis.dualBasis_apply,TensorProduct.tmul_smul,
      TensorProduct.tmul_smul,← TensorProduct.smul_tmul',TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul',← TensorProduct.smul_tmul']

theorem point_coeff (φ : Dual K L) (ψ : Dual K R) (l : L) (r : R)
    (x : Fiber q K K) :
    carry q φ ψ (carry q (point K L l) (point K R r) x) = φ l • ψ r • x := by
  rw [carry_comp,point_comp,point_comp]
  let : AddCommMonoid ↥(Fiber q K K) := (Fiber q K K).addCommMonoid
  let : Module K ↥(Fiber q K K) := (Fiber q K K).module
  refine (bilinear_smul (K := K) (L := K →ₗ[K] K) (R := K →ₗ[K] K)
    (M := ↥(Fiber q K K)) (N := ↥(Fiber q K K)) (action (L := K) (R := K) (M := K) (N := K) q)
    LinearMap.id LinearMap.id x (φ l) (ψ r)).trans ?_
  exact congrArg (fun y : Fiber q K K => φ l • ψ r • y) (carry_id q x)

set_option maxHeartbeats 500000 in
theorem unpack_place (x : (L ⊗[K] R) ⊗[K] Fiber q K K) :
    unpack q b d (place q L R x) = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul z x =>
    induction z using TensorProduct.inductionOn with
    | add l m hl hm => rw [TensorProduct.add_tmul,map_add,map_add,hl,hm]
    | tmul l r =>
      rw [place_pure,unpack_apply]
      simp only [point_coeff]
      let : AddCommMonoid ↥(Fiber q K K) := (Fiber q K K).addCommMonoid
      let : Module K ↥(Fiber q K K) := (Fiber q K K).module
      exact recompose (M := ↥(Fiber q K K)) b d l r x

/-- The pullback for arbitrary exterior factors is their tensor product with the one-site
pullback. -/
def equivalence : ((L ⊗[K] R) ⊗[K] Fiber q K K) ≃ₗ[K] Fiber q L R :=
  LinearEquiv.ofLinear (place q L R) (unpack q b d)
    (LinearMap.ext (place_unpack q b d)) (LinearMap.ext (unpack_place q b d))

/-- The one-dimensional exterior identifies the first coordinate
with the contraction ℓ. -/
def ell : Fiber q K K →ₗ[K] K :=
  (TensorProduct.lid K K).toLinearMap.comp (drop q K K)

theorem tensor_point (l : L) (r : R) (x : K ⊗[K] K) :
    TensorProduct.map (point K L l) (point K R r) x =
      TensorProduct.lid K K x • (l ⊗ₜ[K] r) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h k => rw [map_add,map_add,h,k,add_smul]
  | tmul c d =>
    rw [TensorProduct.map_tmul,point_apply,point_apply,TensorProduct.lid_tmul,
      ← TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_eq_mul,smul_smul]

theorem drop_place (z : L ⊗[K] R) (x : Fiber q K K) :
    drop q L R (place q L R (z ⊗ₜ[K] x)) = ell q x • z := by
  induction z using TensorProduct.inductionOn with
  | add _ _ h k => rw [TensorProduct.add_tmul,map_add,map_add,h,k,smul_add]
  | tmul l r => rw [place_pure,drop_carry,tensor_point]; rfl


end LeanK6.Flag.TensorSlots.Factors
