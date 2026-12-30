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

public import LeanK6.TensorNorms.Filtrations.Lifting

@[expose] public section

/-!
# Lemma 6.2

L = `Local p`, C = Rep(H), and s = `M.gauge` are the norms of Lemma 6.1, for which the
structural maps are integral (`Ribbon`). An object of C is an `Action`, a word is a `Letter`
with a `Form`, and Hom_C(X,Y) is `arrows`. The word P has the basis P.V and its dual P^* the
dual basis, so that an element z of P P^* is a function on P.V × P.V. The object B is given by
an action C and need not be a word; q : P → B is a matrix.

`imageS q` is S = Im(q^*) ⊂ P^*, `subT q` is T ⊂ P S ⊂ P P^* and `ell` is ℓ : T → 1. The scalar
a in the definition of T is unique by `scalar_unique`, T is a subobject by `subT_stable`, and ℓ
is a morphism by `ell_morphism`. The kernel K of q occurs only in the proof.
-/
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 5000

namespace LeanK6.Statements.Lifting
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.TraceBounds LeanK6.TraceBounds.Center
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker

section Linear
variable {K P B : Type} [Field K] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
  (q : Matrix B P K)

/-- S = Im(q^*) ⊂ P^*. -/
def imageS : Submodule K (P → K) := LinearMap.range qᵀ.mulVecLin

/-- P S = P ⊗ S ⊂ P P^*. -/
def subPS : Submodule K (P × P → K) where
  carrier := {z | ∀ i, (fun j => z (i,j)) ∈ imageS q}
  add_mem' hx hy i := (imageS q).add_mem (hx i) (hy i)
  zero_mem' _ := (imageS q).zero_mem
  smul_mem' c _ hx i := (imageS q).smul_mem c (hx i)

/-- coev_B(1) ∈ B B^*. -/
def coevOne (K B : Type) [Field K] [DecidableEq B] : B × B → K := fun x => Duality.cup K B x ()

/-- (id_B ⊗ q^*)(coev_B(1)) ∈ B P^*. -/
def coevQ : B × P → K := ((1 : Matrix B B K) ⊗ₖ qᵀ) *ᵥ coevOne K B

theorem coevQ_apply (x : B × P) : coevQ q x = q x.1 x.2 := by
  simp [coevQ,coevOne,Duality.cup,Duality.cap,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.one_apply]

/-- T = {z ∈ P S | (q ⊗ id)(z) = a (id_B ⊗ q^*)(coev_B(1)) for some a}. -/
def subT : Submodule K (P × P → K) where
  carrier := {z | z ∈ subPS q ∧ ∃ a : K, (q ⊗ₖ (1 : Matrix P P K)) *ᵥ z = a • coevQ q}
  add_mem' := by
    rintro x y ⟨hx,a,ha⟩ ⟨hy,c,hc⟩
    exact ⟨(subPS q).add_mem hx hy,a+c,by rw [Matrix.mulVec_add,ha,hc,add_smul]⟩
  zero_mem' := ⟨(subPS q).zero_mem,0,by rw [Matrix.mulVec_zero,zero_smul]⟩
  smul_mem' := by
    rintro c x ⟨hx,a,ha⟩
    exact ⟨(subPS q).smul_mem c hx,c*a,by rw [Matrix.mulVec_smul,ha,smul_smul]⟩

/-- A map w : B → P with q ∘ w = a gives the element of T with the entries of w ∘ q, on
which ℓ has the value a. -/
theorem flat_scalar (w : Matrix P B K) (a : K) (h : q * w = a • (1 : Matrix B B K)) :
    (q ⊗ₖ (1 : Matrix P P K)) *ᵥ (fun x => (w * q) x.1 x.2) = a • coevQ q := by
  funext x
  have c := congrFun (congrFun (congrArg (· * q) h) x.1) x.2
  change (q * w * q) x.1 x.2 = (a • (1 : Matrix B B K) * q) x.1 x.2 at c
  rw [Matrix.mul_assoc,Matrix.smul_mul,Matrix.one_mul] at c
  rw [Pi.smul_apply,coevQ_apply]
  refine Eq.trans ?_ c
  rw [Matrix.mul_apply]
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply]

theorem flat_mem (w : Matrix P B K) (a : K) (h : q * w = a • (1 : Matrix B B K)) :
    (fun x : P × P => (w * q) x.1 x.2) ∈ subT q :=
  ⟨fun i => ⟨w i,funext fun j => Finset.sum_congr rfl fun _ _ => mul_comm _ _⟩,
    a,flat_scalar q w a h⟩

variable {q} [Nonempty B] (hq : Function.Surjective q.mulVecLin)

include hq in
theorem coevQ_ne : coevQ q ≠ 0 := by
  intro h
  have e : q = 0 := by
    ext i j
    exact (coevQ_apply q (i,j)).symm.trans (congrFun h (i,j))
  obtain ⟨x,hx⟩ := hq 1
  rw [e] at hx
  have h1 := congrFun hx (Classical.arbitrary B)
  rw [Matrix.mulVecLin_apply,Matrix.zero_mulVec] at h1
  exact zero_ne_one h1

include hq in
/-- Since B ≠ 0, the scalar a is determined by z. -/
theorem scalar_unique {a c : K} (h : a • coevQ q = c • coevQ q) : a = c :=
  smul_left_injective K (coevQ_ne hq) h

/-- ℓ : T → 1, ℓ(z) = a. -/
def ell : subT q →ₗ[K] K where
  toFun z := z.property.2.choose
  map_add' x y := scalar_unique hq (by
    rw [← (x+y).property.2.choose_spec,add_smul,← x.property.2.choose_spec,
      ← y.property.2.choose_spec,← Matrix.mulVec_add]; rfl)
  map_smul' c x := scalar_unique hq (by
    rw [← (c•x).property.2.choose_spec,RingHom.id_apply,smul_eq_mul,mul_smul,
      ← x.property.2.choose_spec,← Matrix.mulVec_smul]; rfl)

theorem ell_spec (z : subT q) :
    (q ⊗ₖ (1 : Matrix P P K)) *ᵥ z.val = ell hq z • coevQ q := z.property.2.choose_spec

theorem ell_eq (z : subT q) {a : K}
    (h : (q ⊗ₖ (1 : Matrix P P K)) *ᵥ z.val = a • coevQ q) : ell hq z = a :=
  scalar_unique hq ((ell_spec hq z).symm.trans h)

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The map t̄ : Y → T induced by a map t : Y → X with image contained in T. -/
def induced (t : Matrix (P × P) Y K) (ht : LinearMap.range t.mulVecLin ≤ subT q) :
    (Y → K) →ₗ[K] subT q := t.mulVecLin.codRestrict _ fun v => ht ⟨v,rfl⟩

/-- The matrix of ℓ ∘ t̄ : Y → 1. -/
def ellBar (t : Matrix (P × P) Y K) (ht : LinearMap.range t.mulVecLin ≤ subT q) :
    Matrix Unit Y K := Matrix.of fun _ y => ell hq (induced t ht (Pi.single y 1))

theorem ellBar_mulVec (t : Matrix (P × P) Y K) (ht : LinearMap.range t.mulVecLin ≤ subT q)
    (v : Y → K) (u : Unit) : (ellBar hq t ht *ᵥ v) u = ell hq (induced t ht v) := by
  conv_rhs => rw [pi_eq_sum_univ' v,map_sum,map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul,map_smul,smul_eq_mul,mul_comm]
  refine congrArg (fun w => _ * ell hq (induced t ht w)) (funext fun j => ?_)
  simp [Pi.single_apply]
end Linear

section Objects
variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
  {t : Table ι} (b : Basis ι K H) (hb : Fits b t)
  {P B : Type} [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
  {A : Action t K P} {C : Action t K B} {q : Matrix B P K}

/-- q^* : B^* → P^* is a morphism in C. -/
theorem dual_arrow (h : q ∈ arrows A C) : qᵀ ∈ arrows (dual b hb C) (dual b hb A) := by
  intro j
  rw [dual_entry,dual_entry,← Matrix.transpose_mul,← Matrix.transpose_mul]
  refine congrArg Matrix.transpose ?_
  rw [Matrix.sum_mul,Matrix.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.smul_mul,Matrix.mul_smul,h k]

/-- (id_B ⊗ q^*)(coev_B(1)) is invariant. -/
theorem coevQ_invariant (h : q ∈ arrows A C) (j : ι) :
    (C.tensor (read_valid b hb) (dual b hb A)).mat j *ᵥ coevQ q = counit (read b) j • coevQ q := by
  have n := arrows.tensor (read_valid b hb) (arrows.ident C) (dual_arrow b hb h) j
  have hd : (dual b hb C).mat = Duality.transposeDual C (read b) :=
    funext fun i => dual_entry b hb C i
  have e : (C.tensor (read_valid b hb) (dual b hb C)).mat j *ᵥ coevOne K B =
      counit (read b) j • coevOne K B := by
    have c := Duality.coevaluation (read_valid b hb) C j
    rw [← hd] at c
    funext x
    exact congrFun (congrFun c x) ()
  rw [coevQ,Matrix.mulVec_mulVec,← n,← Matrix.mulVec_mulVec,e,Matrix.mulVec_smul]

/-- P S is a subobject of P P^*. -/
theorem subPS_eq : subPS q = LinearMap.range ((1 : Matrix P P K) ⊗ₖ qᵀ).mulVecLin := by
  have key (w : P × B → K) (i j : P) :
      (((1 : Matrix P P K) ⊗ₖ qᵀ) *ᵥ w) (i,j) = (qᵀ *ᵥ fun k => w (i,k)) j := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply]
  ext z
  constructor
  · intro h
    choose w hw using h
    refine ⟨fun x => w x.1 x.2,funext fun x => ?_⟩
    exact (key _ x.1 x.2).trans (congrFun (hw x.1) x.2)
  · rintro ⟨w,rfl⟩ i
    exact ⟨fun k => w (i,k),funext fun j => (key w i j).symm⟩

/-- T is a subobject of P P^*. -/
theorem subT_stable (h : q ∈ arrows A C) (j : ι) (z : P × P → K) (hz : z ∈ subT q) :
    (A.tensor (read_valid b hb) (dual b hb A)).mat j *ᵥ z ∈ subT q := by
  obtain ⟨hs,a,ha⟩ := hz
  refine ⟨?_,a * counit (read b) j,?_⟩
  · rw [subPS_eq] at hs ⊢
    obtain ⟨w,rfl⟩ := hs
    refine ⟨(A.tensor (read_valid b hb) (dual b hb C)).mat j *ᵥ w,?_⟩
    rw [Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
      arrows.tensor (read_valid b hb) (arrows.ident A) (dual_arrow b hb h) j]
  · rw [Matrix.mulVec_mulVec,arrows.tensor (read_valid b hb) h (arrows.ident (dual b hb A)) j,
      ← Matrix.mulVec_mulVec,ha,Matrix.mulVec_smul,coevQ_invariant b hb h,smul_smul]

variable [Nonempty B] (hq : Function.Surjective q.mulVecLin)

/-- ℓ : T → 1 is a morphism in C. -/
theorem ell_morphism (h : q ∈ arrows A C) (j : ι) (z : subT q) :
    ell hq ⟨_,subT_stable b hb h j z.val z.property⟩ = counit (read b) j * ell hq z := by
  refine ell_eq hq _ ?_
  rw [Matrix.mulVec_mulVec,arrows.tensor (read_valid b hb) h (arrows.ident (dual b hb A)) j,
    ← Matrix.mulVec_mulVec,ell_spec hq z,Matrix.mulVec_smul,coevQ_invariant b hb h,smul_smul,
    mul_comm]

/-- ℓ ∘ t̄ is a morphism in C. -/
theorem ellBar_arrow (h : q ∈ arrows A C) {Y : Type} [Fintype Y] [DecidableEq Y]
    {D : Action t K Y} {f : Matrix (P × P) Y K}
    (hf : f ∈ arrows D (A.tensor (read_valid b hb) (dual b hb A)))
    (hT : LinearMap.range f.mulVecLin ≤ subT q) :
    ellBar hq f hT ∈ arrows D (Letter.empty b hb (read_valid b hb)).R := by
  intro j
  have hu : (Letter.empty b hb (read_valid b hb)).R.mat j =
      counit (read b) j • (1 : Matrix Unit Unit K) := rfl
  rw [hu,Matrix.smul_mul,Matrix.one_mul]
  ext u y
  have e : induced f hT (D.mat j *ᵥ Pi.single y 1) =
      ⟨_,subT_stable b hb h j _ (induced f hT (Pi.single y 1)).property⟩ := Subtype.ext (by
    change f *ᵥ (D.mat j *ᵥ Pi.single y 1) = _ *ᵥ (f *ᵥ Pi.single y 1)
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hf j])
  have l : (ellBar hq f hT * D.mat j) u y = (ellBar hq f hT *ᵥ (D.mat j *ᵥ Pi.single y 1)) u := by
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_single_one]; rfl
  rw [l,ellBar_mulVec,e,ell_morphism b hb hq h]; rfl
end Objects

section Main
variable {p : ℕ} [Fact p.Prime] {H : Type} [Ring H] [HopfAlgebra (Local p) H]
  {m : ℕ} {d : Fin m → ℕ} [∀ j, NeZero (d j)] {b : Basis (BlockIx d) (Local p) H}
  {hb : Fits b (matrixTable d)}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}

/-- **Lemma 6.2**, for norms on all objects of K.
Let q : P → B ≠ 0 be an epimorphism in C from a word P, X = P P^*, and let
T ⊂ X and ℓ : T → 1 be as above. For every ε > 0 there are a word Y and a morphism t : Y → X
with image contained in T such that s(ℓ ∘ t̄) < s(t) + ε. Here s(t) is computed in
Hom_C(Y,X). -/
theorem lemma_6_2_forms {M : Forgotten b hb} (R : M.Ribbon hs)
    {P : Letter.{0} (matrixTable d) (read b)} (u : Form b hb P)
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B] (C : Action (matrixTable d) (Local p) B)
    (q : Matrix B P.V (Local p)) (h : q ∈ arrows P.R C) (hq : Function.Surjective q.mulVecLin)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (Y : Letter.{0} (matrixTable d) (read b)) (y : Form b hb Y)
      (t : arrows Y.R (P.R.tensor (read_valid b hb) (dual b hb P.R)))
      (hT : LinearMap.range t.val.mulVecLin ≤ subT q),
      M.gauge y .unit ⟨ellBar hq t.val hT,ellBar_arrow b hb hq h t.property hT⟩ <
        M.gauge y (u.tensor (u.dual hs)) t + (ε : WithTop ℝ) := by
  -- a linear section of q, possibly non-equivariant
  obtain ⟨g,hg⟩ : ∃ g : Matrix P.V B (Local p), q * g = 1 := by
    choose g hg using fun j : B => hq (Pi.single j 1)
    refine ⟨Matrix.of fun i j => g j i,?_⟩
    ext i j
    refine (congrFun (hg j) i).trans ?_
    rw [Pi.single_apply,Matrix.one_apply]
  -- the family of all words Y, by the comparison of the two filtrations
  obtain ⟨⟨_,⟨⟨Y,y⟩,rfl⟩⟩,t₀,a,ha,ht,-,hqt,hlt⟩ :=
    R.scalar_lifts C h hg (fun x r h => local_spherical p x r h) (ν_surjective p) u u ε hε
  let e := Fintype.equivFin Y.V
  let t : Matrix (P.V × P.V) Y.V (Local p) := Forgotten.Samples.pair e fun k => t₀ k * q
  change Forgotten.Samples.row e a ∈ arrows _ _ at ha
  change t ∈ arrows Y.R (P.R.tensor (read_valid b hb) (dual b hb P.R)) at ht
  change M.rate y .unit (Forgotten.Samples.row e a) < M.rate y (u.tensor (u.dual hs)) t + _ at hlt
  have col (k : Y.V) : (t *ᵥ Pi.single k 1) = fun x => (t₀ (e k) * q) x.1 x.2 := by
    rw [Matrix.mulVec_single_one]; rfl
  -- the columns of t lie in T, and ℓ takes the values a on them
  have eq (k : Y.V) : (q ⊗ₖ (1 : Matrix P.V P.V (Local p))) *ᵥ (t *ᵥ Pi.single k 1) =
      a (e k) • coevQ q := by
    rw [col]
    exact flat_scalar q _ _ (hqt (e k))
  have mem (k : Y.V) : t *ᵥ Pi.single k 1 ∈ subT q := by
    rw [col]
    exact flat_mem q _ _ (hqt (e k))
  have hT : LinearMap.range t.mulVecLin ≤ subT q := by
    rw [Matrix.range_mulVecLin,Submodule.span_le]
    rintro _ ⟨k,rfl⟩
    rw [← Matrix.mulVec_single_one]
    exact mem k
  have row : ellBar hq t hT = Forgotten.Samples.row e a := by
    ext _ k
    exact ell_eq hq _ (eq k)
  refine ⟨Y,y,⟨t,ht⟩,hT,?_⟩
  rw [M.rate_of _ _ _ ha,M.rate_of _ _ _ ht] at hlt
  have z : (⟨ellBar hq t hT,ellBar_arrow b hb hq h ht hT⟩ : arrows Y.R _) = ⟨_,ha⟩ :=
    Subtype.ext row
  rw [z]
  exact hlt
end Main

end LeanK6.Statements.Lifting
