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

public import LeanK6.TensorNorms.FusionNorms.Rep
public import LeanK6.TensorNorms.Filtrations.Form
public import LeanK6.Algebra.Double.Faithful
public import Mathlib.RingTheory.Norm.Defs
public import LeanK6.TensorNorms.WordNorms.Central
public import LeanK6.TensorNorms.SimpleObjects.Family

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Objects of the Drinfeld centre Z(C) as Yetter–Drinfeld modules

Let β be a half-braiding on an object X of C = Rep(H). By naturality in the second variable it
is determined by its value on the regular module, applied to X ⊗ 1. This gives a coaction of H
on X, and β is the braiding of the Yetter–Drinfeld module (`half_eq`).
-/
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 140000

namespace LeanK6.Statements.Fusion
open CategoryTheory MonoidalCategory Matrix Module
open LeanK6.IntegralTensors.RegularMeridian LeanK6.GroundField
open LeanK6.Power.Half LeanK6.Power.Half.Double
open scoped Kronecker

variable {L H ι : Type} [Field L] [Ring H] [HopfAlgebra L H] [Fintype ι] [DecidableEq ι]
  {t : Table ι} (b : Basis ι L H) (hb : Fits b t)

theorem basis_one (hb : Fits b t) : ∑ i, (t.unitCoeff i : L) • b i = 1 := by
  simp only [← hb.1]
  exact b.sum_repr _

theorem basis_mul (hb : Fits b t) (i j : ι) :
    b i * b j = ∑ k, (t.mulCoeff i j k : L) • b k := by
  simp only [← hb.2]
  exact (b.sum_repr _).symm

/-- A representation in the basis b. -/
def toAct {V : Type} [Fintype V] [DecidableEq V] (P : H →ₐ[L] Matrix V V L) : Action t L V where
  mat i := P (b i)
  unit := by rw [← map_one P,← basis_one b hb,map_sum]; simp only [map_smul]
  mul i j := by rw [← map_mul,basis_mul b hb,map_sum]; simp only [map_smul]

section
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  (P : H →ₐ[L] Matrix V V L) (Q : H →ₐ[L] Matrix W W L)

theorem toAct_mat (i : ι) : (toAct b hb P).mat i = P (b i) := rfl

theorem mem_arrows (f : Matrix W V L) :
    f ∈ arrows (toAct b hb P) (toAct b hb Q) ↔ Rep.Hom P Q f := by
  refine ⟨fun h g => ?_,fun h j => (h (b j)).symm⟩
  rw [← b.sum_repr g,map_sum,map_sum,Matrix.sum_mul,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,Matrix.smul_mul,Matrix.mul_smul]
  exact congrArg _ (h i).symm

theorem pair_basis (h : ι) : Rep.pair P Q (b h) =
    ∑ a, ∑ c, comul (read b) h a c • (P (b a) ⊗ₖ Q (b c)) := by
  rw [Rep.pair_eq,← (expansion b (b h)).eq,map_sum]
  change ∑ i : ι × ι, _ = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  change P (_ • b a) ⊗ₖ Q (b c) = _
  rw [map_smul,Matrix.smul_kronecker]
  rfl

theorem toAct_pair : toAct b hb (Rep.pair P Q) =
    (toAct b hb P).tensor (read_valid b hb) (toAct b hb Q) := by
  have e : (toAct b hb (Rep.pair P Q)).mat =
      ((toAct b hb P).tensor (read_valid b hb) (toAct b hb Q)).mat := by
    funext h
    exact (pair_basis b P Q h).trans (by simp only [Action.tensor,combine_apply]; rfl)
  revert e
  generalize toAct b hb (Rep.pair P Q) = A
  generalize (toAct b hb P).tensor (read_valid b hb) (toAct b hb Q) = B
  intro e
  cases A; cases B; cases e; rfl
end

/-- The left regular module. -/
def reg : RepCat L H := ⟨ι,Algebra.leftMulMatrix b⟩

theorem reg_apply (h : H) (i j : ι) : (reg b).ρ h i j = b.repr (h * b j) i :=
  Algebra.leftMulMatrix_eq_repr_mul b h i j

theorem reg_unit (hb : Fits b t) (h : H) (i : ι) :
    ∑ j, (reg b).ρ h i j * (t.unitCoeff j : L) = b.repr h i := by
  have e : b.repr (h * ∑ j, (t.unitCoeff j : L) • b j) i = b.repr h i := by
    rw [basis_one b hb,mul_one]
  rw [← e,Finset.mul_sum,map_sum,Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm,map_smul,Finsupp.smul_apply,smul_eq_mul,mul_comm]
  exact congrArg _ (reg_apply b h i j)

/-- The map H → W, h ↦ h w. -/
def orbit (W : RepCat L H) (w : W.V → L) : reg b ⟶ W :=
  RepCat.ofMat (X := reg b) (Matrix.of fun d (h : ι) => (W.ρ (b h) *ᵥ w) d) (fun g => by
    ext d j
    change (∑ e, W.ρ g d e * (W.ρ (b j) *ᵥ w) e) =
      ∑ k, (W.ρ (b k) *ᵥ w) d * (reg b).ρ g k j
    have l : (∑ e, W.ρ g d e * (W.ρ (b j) *ᵥ w) e) = (W.ρ (g * b j) *ᵥ w) d := by
      rw [map_mul,← Matrix.mulVec_mulVec]; rfl
    rw [l]
    conv_lhs => rw [← b.sum_repr (g * b j)]
    rw [map_sum,Matrix.sum_mulVec,Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul,Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,mul_comm]
    exact congrArg _ (reg_apply b g k j).symm)

theorem orbit_apply (W : RepCat L H) (w : W.V → L) (d : W.V) (h : ι) :
    RepCat.mat (orbit b W w) d h = (W.ρ (b h) *ᵥ w) d := rfl

theorem orbit_unit (hb : Fits b t) (W : RepCat L H) (w : W.V → L) (d : W.V) :
    ∑ h : ι, RepCat.mat (orbit b W w) d h * (t.unitCoeff h : L) = w d := by
  simp only [orbit_apply]
  have e : (W.ρ (∑ h, (t.unitCoeff h : L) • b h) *ᵥ w) d = w d := by
    rw [basis_one b hb,map_one,Matrix.one_mulVec]
  rw [← e,map_sum,Matrix.sum_mulVec,Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul,Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,mul_comm]

section Half
variable {X : RepCat L H} (β : HalfBraiding X)

/-- The matrix of the half-braiding X ⊗ U → U ⊗ X. -/
def halfMat (U : RepCat L H) : Matrix (U.V × X.V) (X.V × U.V) L := RepCat.mat (β.β U).hom

/-- The coefficients of the coaction: β(x ⊗ 1) = ∑ b_h ⊗ A_h x. -/
def coMat (t : Table ι) (h : ι) : Matrix X.V X.V L := Matrix.of fun y y' =>
  ∑ j : ι, halfMat β (reg b) (h,y) (y',j) * (t.unitCoeff j : L)

theorem kron_vec {A B C D : Type} [Fintype B] [Fintype D] (M : Matrix A B L) (N : Matrix C D L)
    (v : B → L) (w : D → L) (p : A × C) :
    ((M ⊗ₖ N) *ᵥ fun q => v q.1 * w q.2) p = (M *ᵥ v) p.1 * (N *ᵥ w) p.2 := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
    mul_mul_mul_comm (M p.1 a) (N p.2 c) (v a) (w c)

theorem kron_one_vec {A B C : Type} [Fintype B] [Fintype C] [DecidableEq C] (M : Matrix A B L)
    (v : B × C → L) (a : A) (c : C) :
    ((M ⊗ₖ (1 : Matrix C C L)) *ᵥ v) (a,c) = ∑ e, M a e * v (e,c) := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply]

/-- The vector x ⊗ 1 in X ⊗ H. -/
def atOne (t : Table ι) (y : X.V) : X.V × ι → L :=
  fun p => (Pi.single y 1 : X.V → L) p.1 * (t.unitCoeff p.2 : L)

theorem half_atOne (h : ι) (y y' : X.V) :
    (halfMat β (reg b) *ᵥ atOne t y') (h,y) = coMat b β t h y y' := by
  refine (Fintype.sum_prod_type _).trans ?_
  rw [Finset.sum_eq_single y' (fun z _ hz => Finset.sum_eq_zero fun j _ => by
    simp [atOne,hz]) (fun h => absurd (Finset.mem_univ _) h)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [atOne]

/-- β on X ⊗ U is given by the coaction and the action of H on U. -/
theorem half_entry (hb : Fits b t) (U : RepCat L H) (d : U.V) (y : X.V) (y' : X.V) (d' : U.V) :
    halfMat β U (d,y) (y',d') = ∑ h, coMat b β t h y y' * U.ρ (b h) d d' := by
  have n : halfMat β U * ((1 : Matrix X.V X.V L) ⊗ₖ RepCat.mat (orbit b U (Pi.single d' 1))) =
      (RepCat.mat (orbit b U (Pi.single d' 1)) ⊗ₖ (1 : Matrix X.V X.V L)) * halfMat β (reg b) :=
    congrArg RepCat.mat (β.naturality (orbit b U (Pi.single d' 1)))
  have e := congrFun (congrArg (· *ᵥ atOne t y') n) (d,y)
  simp only [← Matrix.mulVec_mulVec] at e
  have l : ((1 : Matrix X.V X.V L) ⊗ₖ RepCat.mat (orbit b U (Pi.single d' 1))) *ᵥ atOne t y' =
      Pi.single (y',d') 1 := by
    funext p
    refine (kron_vec (1 : Matrix X.V X.V L) (RepCat.mat (orbit b U (Pi.single d' 1)))
      (Pi.single y' 1) (fun j => (t.unitCoeff j : L)) p).trans ?_
    rw [Matrix.one_mulVec]
    refine (congrArg (fun a : L => (Pi.single y' 1 : X.V → L) p.1 * a)
      (orbit_unit b hb U (Pi.single d' 1) p.2)).trans ?_
    obtain ⟨z,e⟩ := p
    by_cases h1 : z = y' <;> by_cases h2 : e = d' <;> simp [Pi.single_apply,h1,h2]
  rw [l,Matrix.mulVec_single_one] at e
  refine e.trans ((kron_one_vec _ _ d y).trans (Finset.sum_congr rfl fun h _ => ?_))
  refine (congrArg _ (half_atOne b β h y y')).trans ?_
  rw [orbit_apply,Matrix.mulVec_single_one,mul_comm]
  rfl

theorem half_monoidal (U W : RepCat L H) (d : U.V) (e : W.V) (y y' : X.V) (d' : U.V) (e' : W.V) :
    halfMat β (U ⊗ W) ((d,e),y) (y',(d',e')) =
      ∑ z, halfMat β W (e,y) (z,e') * halfMat β U (d,z) (y',d') := by
  have m := congrFun (congrFun (congrArg RepCat.mat (β.monoidal U W)) ((d,e),y)) (y',(d',e'))
  refine m.trans ?_
  change (Rep.shift L (Equiv.prodAssoc U.V W.V X.V).symm *
    ((1 : Matrix U.V U.V L) ⊗ₖ halfMat β W) * Rep.shift L (Equiv.prodAssoc U.V X.V W.V) *
      (halfMat β U ⊗ₖ (1 : Matrix W.V W.V L)) * Rep.shift L (Equiv.prodAssoc X.V U.V W.V).symm)
        ((d,e),y) (y',(d',e')) = _
  rw [Rep.mul_shift]
  simp only [Matrix.mul_assoc]
  rw [Rep.shift_mul,Matrix.mul_apply]
  simp only [Rep.shift_mul]
  simp [Fintype.sum_prod_type,Matrix.one_apply]

theorem unit_pair (hb : Fits b t) (h a c : ι) :
    ∑ j, ∑ k, Rep.pair (reg b).ρ (reg b).ρ (b h) (a,c) (j,k) *
      ((t.unitCoeff j : L) * (t.unitCoeff k : L)) = comul (read b) h a c := by
  have r (i j : ι) : ∑ k, (reg b).ρ (b i) j k * (t.unitCoeff k : L) = if i = j then 1 else 0 := by
    rw [reg_unit b hb,b.repr_self,Finsupp.single_apply]
    simp only [eq_comm]
  have key (a' c' : ι) : ∑ j, ∑ k, ((reg b).ρ (b a') ⊗ₖ (reg b).ρ (b c')) (a,c) (j,k) *
      ((t.unitCoeff j : L) * (t.unitCoeff k : L)) =
        (if a' = a then 1 else 0) * (if c' = c then 1 else 0) := by
    rw [← r,← r,Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  rw [pair_basis]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
  calc
    _ = ∑ a', ∑ c', comul (read b) h a' c' * ∑ j, ∑ k,
        ((reg b).ρ (b a') ⊗ₖ (reg b).ρ (b c')) (a,c) (j,k) *
          ((t.unitCoeff j : L) * (t.unitCoeff k : L)) := by
      simp only [Finset.mul_sum,mul_assoc]
      have s (f : ι → ι → ι → ι → L) :
          ∑ j, ∑ k, ∑ a, ∑ c, f j k a c = ∑ a, ∑ c, ∑ j, ∑ k, f j k a c := by
        have e : ∑ x : ι × ι, ∑ y : ι × ι, f x.1 x.2 y.1 y.2 =
          ∑ y : ι × ι, ∑ x : ι × ι, f x.1 x.2 y.1 y.2 := Finset.sum_comm
        simpa only [Fintype.sum_prod_type] using e
      exact s _
    _ = _ := by
      simp only [key]
      simp

theorem rearrange (a c u v : L) : a * c * (u * v) = a * v * (c * u) := by ring

theorem rearrange' (a f u : L) : a * (f * u) = a * u * f := by ring

theorem co_assoc (hb : Fits b t) (a c : ι) :
    coMat b β t c * coMat b β t a = ∑ k, comul (read b) k a c • coMat b β t k := by
  ext y y'
  have m : ∑ j : ι, ∑ k : ι, halfMat β (reg b ⊗ reg b) ((a,c),y) (y',(j,k)) *
      ((t.unitCoeff j : L) * (t.unitCoeff k : L)) = ∑ j : ι, ∑ k : ι,
        (∑ z, halfMat β (reg b) (c,y) (z,k) * halfMat β (reg b) (a,z) (y',j)) *
          ((t.unitCoeff j : L) * (t.unitCoeff k : L)) :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      congrArg (· * _) (half_monoidal β (reg b) (reg b) a c y y' j k)
  have l : ∑ j : ι, ∑ k : ι, halfMat β (reg b ⊗ reg b) ((a,c),y) (y',(j,k)) *
      ((t.unitCoeff j : L) * (t.unitCoeff k : L)) =
        ∑ h, coMat b β t h y y' * comul (read b) h a c := by
    have e (j k : ι) : halfMat β (reg b ⊗ reg b) ((a,c),y) (y',(j,k)) =
        ∑ h, coMat b β t h y y' * Rep.pair (reg b).ρ (reg b).ρ (b h) (a,c) (j,k) :=
      half_entry b β hb (reg b ⊗ reg b) (a,c) y y' (j,k)
    simp only [e,Finset.sum_mul,← unit_pair b hb,Finset.mul_sum]
    conv_lhs => enter [2,j]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_
    exact mul_assoc _ _ _
  have r : ∑ j : ι, ∑ k : ι,
      (∑ z, halfMat β (reg b) (c,y) (z,k) * halfMat β (reg b) (a,z) (y',j)) *
        ((t.unitCoeff j : L) * (t.unitCoeff k : L)) =
          ∑ z, coMat b β t c y z * coMat b β t a z y' := by
    simp only [Finset.sum_mul]
    conv_lhs => enter [2,j]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    change _ = (∑ k : ι, halfMat β (reg b) (c,y) (z,k) * (t.unitCoeff k : L)) *
      ∑ j : ι, halfMat β (reg b) (a,z) (y',j) * (t.unitCoeff j : L)
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    exact rearrange _ _ _ _
  rw [l,r] at m
  rw [Matrix.mul_apply,← m,Matrix.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem co_unital (hb : Fits b t) :
    ∑ h, counit (read b) h • coMat b β t h = 1 := by
  let E : Matrix X.V X.V L := ∑ h, counit (read b) h • coMat b β t h
  have hx := read_valid b hb
  have ee : E * E = E := by
    simp only [E,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,co_assoc b β hb,
      Finset.smul_sum,smul_smul]
    conv_lhs => enter [2,i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [← Finset.sum_smul]
    congr 1
    have h (a : ι) : ∑ i, comul (read b) k a i * counit (read b) i = if a = k then 1 else 0 := by
      have := hx.2.2.2.2.2.2.1 k a
      simpa [eq_comm] using this
    calc
      _ = ∑ a, counit (read b) a * ∑ i, comul (read b) k a i * counit (read b) i := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by simp [h]
  let D : Matrix X.V X.V L := Matrix.of fun y y' =>
    RepCat.mat (β.β (𝟙_ (RepCat L H))).inv (y,()) ((),y')
  have ed : E * D = 1 := by
    have i := congrArg RepCat.mat (β.β (𝟙_ (RepCat L H))).inv_hom_id
    ext y y'
    have j := congrFun (congrFun i ((),y)) ((),y')
    have en (z : X.V) : E y z = halfMat β (𝟙_ (RepCat L H)) ((),y) (z,()) := by
      refine Eq.trans ?_ (half_entry b β hb (𝟙_ (RepCat L H)) () y z ()).symm
      simp only [E,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
      refine Finset.sum_congr rfl fun h _ => ?_
      have u : (𝟙_ (RepCat L H)).ρ (b h) () () = counit (read b) h := by
        change Rep.unit L H (b h) () () = _
        rw [Rep.unit_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
        rfl
      rw [u,mul_comm]
    rw [Matrix.mul_apply]
    simp only [en]
    refine Eq.trans ?_ (j.trans ?_)
    · refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
      refine Finset.sum_congr rfl fun z _ => ?_
      exact (Fintype.sum_unique (fun k : Unit => halfMat β (𝟙_ (RepCat L H)) ((),y) (z,k) *
        RepCat.mat (β.β (𝟙_ (RepCat L H))).inv (z,k) ((),y'))).symm
    · change (1 : Matrix (Unit × X.V) (Unit × X.V) L) ((),y) ((),y') = _
      simp [Matrix.one_apply]
  calc
    E = E * (E * D) := by rw [ed,Matrix.mul_one]
    _ = 1 := by rw [← Matrix.mul_assoc,ee,ed]

/-- The coaction of H on X given by a half-braiding on X. -/
def coact : Coaction (read b) X.V where
  mat := coMat b β t
  counital := co_unital b β hb
  coassoc := co_assoc b β hb

/-- The half-braiding of X is the braiding of Yetter–Drinfeld modules. -/
theorem half_eq (U : RepCat L H) :
    halfMat β U = cross (coact b hb β) (toAct b hb U.ρ) := by
  ext ⟨d,y⟩ ⟨y',d'⟩
  exact half_entry b β hb U d y y' d'

theorem reg_basis (hb : Fits b t) (a g r : ι) : (reg b).ρ (b a) r g = (t.mulCoeff a g r : L) :=
  (reg_apply b (b a) r g).trans (hb.2 a g r)

theorem co_yd : CompatibleActionCoaction (toAct b hb X.ρ) (coact b hb β) := by
  intro h r
  have n := RepCat.maps (β.β (reg b)).hom (b h)
  have key₁ (a c : ι) (y y' : X.V) :
      (halfMat β (reg b) *ᵥ ((X.ρ (b a) ⊗ₖ (reg b).ρ (b c)) *ᵥ atOne t y')) (r,y) =
        ∑ g, (t.mulCoeff g c r : L) * (coMat b β t g * X.ρ (b a)) y y' := by
    have u : (X.ρ (b a) ⊗ₖ (reg b).ρ (b c)) *ᵥ atOne t y' =
        fun p => X.ρ (b a) p.1 y' * if p.2 = c then 1 else 0 := by
      funext p
      refine (kron_vec (X.ρ (b a)) ((reg b).ρ (b c)) (Pi.single y' 1)
        (fun j => (t.unitCoeff j : L)) p).trans ?_
      rw [Matrix.mulVec_single_one]
      refine congrArg (fun s : L => X.ρ (b a) p.1 y' * s) ((reg_unit b hb (b c) p.2).trans ?_)
      rw [b.repr_self,Finsupp.single_apply]
    rw [u]
    refine (Fintype.sum_prod_type _).trans ?_
    have e (z : X.V) : ∑ k : ι, halfMat β (reg b) (r,y) (z,k) *
        (X.ρ (b a) z y' * if k = c then 1 else 0) =
          ∑ g, (t.mulCoeff g c r : L) * (coMat b β t g y z * X.ρ (b a) z y') := by
      rw [Finset.sum_eq_single c (fun k _ hk => by simp [hk])
        (fun h => absurd (Finset.mem_univ _) h),ite_eq_left rfl,mul_one]
      refine (congrArg (· * X.ρ (b a) z y') (half_entry b β hb (reg b) r y z c)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [reg_basis b hb]
      ring
    refine (Finset.sum_congr rfl fun z _ => e z).trans ?_
    rw [Finset.sum_comm]
    simp only [Matrix.mul_apply,Finset.mul_sum]
  have key₂ (a c : ι) (y y' : X.V) :
      (((reg b).ρ (b a) ⊗ₖ X.ρ (b c)) *ᵥ (halfMat β (reg b) *ᵥ atOne t y')) (r,y) =
        ∑ g, (t.mulCoeff a g r : L) * (X.ρ (b c) * coMat b β t g) y y' := by
    refine (Fintype.sum_prod_type _).trans ?_
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Matrix.mul_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    refine (congrArg (fun s : L => (reg b).ρ (b a) r g * X.ρ (b c) y z * s)
      (half_atOne b β g z y')).trans ?_
    rw [reg_basis b hb,mul_assoc]
  ext y y'
  have e : ((Rep.pair (reg b).ρ X.ρ (b h) * halfMat β (reg b)) *ᵥ atOne t y') (r,y) =
      ((halfMat β (reg b) * Rep.pair X.ρ (reg b).ρ (b h)) *ᵥ atOne t y') (r,y) :=
    congrFun (congrArg (· *ᵥ atOne t y') n) (r,y)
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,pair_basis,pair_basis] at e
  simp only [Matrix.sum_mulVec,Matrix.mulVec_sum,Matrix.smul_mulVec,Matrix.mulVec_smul,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,key₁,key₂,Finset.mul_sum,← mul_assoc] at e
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact e.symm

/-- The Yetter–Drinfeld module of an object of Z(C). -/
def letterOf (Z : Center (RepCat L H)) : Letter.{0} t (read b) where
  V := Z.1.V
  R := toAct b hb Z.1.ρ
  A := coact b hb Z.2
  compatible := co_yd b hb Z.2

theorem half_letter (Z : Center (RepCat L H)) (U : Center (RepCat L H)) :
    halfMat Z.2 U.1 = cross (letterOf b hb Z).A (letterOf b hb U).R := half_eq b hb Z.2 U.1
end Half

/-- Two Yetter–Drinfeld modules with the same matrices are isomorphic. -/
def sameLetter {X : Letter.{0} t (read b)} {R : Action t L X.V} {A : Coaction (read b) X.V}
    {c : CompatibleActionCoaction R A} (hR : X.R.mat = R.mat) (hA : X.A.mat = A.mat) :
    LeanK6.Simple.Iso X ⟨X.V,R,A,c⟩ where
  f := 1
  g := 1
  hf := ⟨fun h => by rw [Matrix.one_mul,Matrix.mul_one,hR],
    fun h => by rw [Matrix.one_mul,Matrix.mul_one,hA]⟩
  hg := ⟨fun h => by rw [Matrix.one_mul,Matrix.mul_one,hR],
    fun h => by rw [Matrix.one_mul,Matrix.mul_one,hA]⟩
  fg := Matrix.one_mul _
  gf := Matrix.one_mul _

/-- β on X ⊗ H. -/
def regMat {X : RepCat L H} (β : HalfBraiding X) : Matrix (ι × X.V) (X.V × ι) L :=
  halfMat β (reg b)

/-- A morphism of Z(C) is a morphism of Yetter–Drinfeld modules. -/
theorem center_maps {Z W : Center (RepCat L H)} (f : Z ⟶ W) :
    RepCat.mat f.f ∈ Maps (letterOf b hb Z) (letterOf b hb W) := by
  refine ⟨(mem_arrows b hb _ _ _).mpr (RepCat.maps f.f),fun h => ?_⟩
  have n : regMat b W.2 * (RepCat.mat f.f ⊗ₖ (1 : Matrix ι ι L)) =
      ((1 : Matrix ι ι L) ⊗ₖ RepCat.mat f.f) * regMat b Z.2 :=
    congrArg RepCat.mat (f.comm (reg b))
  ext y y'
  have e : ((regMat b W.2 * (RepCat.mat f.f ⊗ₖ (1 : Matrix ι ι L))) *ᵥ atOne t y') (h,y) =
      ((((1 : Matrix ι ι L) ⊗ₖ RepCat.mat f.f) * regMat b Z.2) *ᵥ atOne t y') (h,y) :=
    congrFun (congrArg (· *ᵥ atOne t y') n) (h,y)
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec] at e
  have l : (regMat b W.2 *ᵥ ((RepCat.mat f.f ⊗ₖ (1 : Matrix ι ι L)) *ᵥ atOne t y')) (h,y) =
      (coMat b W.2 t h * RepCat.mat f.f) y y' := by
    refine (Fintype.sum_prod_type _).trans ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    refine Eq.trans ?_ (Finset.sum_mul _ _ _).symm
    refine Finset.sum_congr rfl fun k _ => ?_
    refine (congrArg (fun s : L => regMat b W.2 (h,y) (z,k) * s)
      ((kron_vec (RepCat.mat f.f) (1 : Matrix ι ι L) (Pi.single y' 1)
        (fun j => (t.unitCoeff j : L)) (z,k)).trans ?_)).trans
          (rearrange' _ _ _)
    rw [Matrix.mulVec_single_one,Matrix.one_mulVec]
    rfl
  have r : (((1 : Matrix ι ι L) ⊗ₖ RepCat.mat f.f) *ᵥ (regMat b Z.2 *ᵥ atOne t y')) (h,y) =
      (RepCat.mat f.f * coMat b Z.2 t h) y y' := by
    refine (Fintype.sum_prod_type _).trans ?_
    rw [Finset.sum_eq_single h (fun k _ hk => Finset.sum_eq_zero fun z _ => by
      change (1 : Matrix ι ι L) h k * RepCat.mat f.f y z * _ = 0
      rw [Matrix.one_apply_ne hk.symm,zero_mul,zero_mul])
      (fun h => absurd (Finset.mem_univ _) h),Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    refine (congrArg (fun s : L => _ * s) (half_atOne b Z.2 h z y')).trans ?_
    change (1 : Matrix ι ι L) h h * RepCat.mat f.f y z * _ = _
    rw [Matrix.one_apply_eq,one_mul]
  exact r.symm.trans (e.symm.trans l)

theorem half_tensor (Z W : Center (RepCat L H)) (U : RepCat L H) (d d' : U.V)
    (y₁ z₁ : Z.1.V) (y₂ z₂ : W.1.V) :
    halfMat (Z ⊗ W).2 U (d,(y₁,y₂)) ((z₁,z₂),d') =
      ∑ e, halfMat Z.2 U (d,y₁) (z₁,e) * halfMat W.2 U (e,y₂) (z₂,d') := by
  change (Rep.shift L (Equiv.prodAssoc U.V Z.1.V W.1.V) *
    (halfMat Z.2 U ⊗ₖ (1 : Matrix W.1.V W.1.V L)) *
      Rep.shift L (Equiv.prodAssoc Z.1.V U.V W.1.V).symm *
        ((1 : Matrix Z.1.V Z.1.V L) ⊗ₖ halfMat W.2 U) *
          Rep.shift L (Equiv.prodAssoc Z.1.V W.1.V U.V)) (d,(y₁,y₂)) ((z₁,z₂),d') = _
  rw [Rep.mul_shift]
  simp only [Matrix.mul_assoc]
  rw [Rep.shift_mul,Matrix.mul_apply]
  simp only [Rep.shift_mul]
  simp [Fintype.sum_prod_type,Matrix.one_apply]

theorem co_tensor (Z W : Center (RepCat L H)) (h : ι) :
    (letterOf b hb (Z ⊗ W)).A.mat h =
      ((letterOf b hb Z).A.tensor (read_valid b hb) (letterOf b hb W).A).mat h := by
  ext ⟨y₁,y₂⟩ ⟨z₁,z₂⟩
  change ∑ j : ι, halfMat (Z ⊗ W).2 (reg b) (h,(y₁,y₂)) ((z₁,z₂),j) * (t.unitCoeff j : L) =
    combine (coMat b Z.2 t) (coMat b W.2 t) (fun a c => (t.mulCoeff a c h : L)) (y₁,y₂) (z₁,z₂)
  have e (j : ι) : halfMat (Z ⊗ W).2 (reg b) (h,(y₁,y₂)) ((z₁,z₂),j) = ∑ e : ι,
      (∑ g, coMat b Z.2 t g y₁ z₁ * (t.mulCoeff g e h : L)) *
        halfMat W.2 (reg b) (e,y₂) (z₂,j) := by
    refine (half_tensor Z W (reg b) h j y₁ z₁ y₂ z₂).trans (Finset.sum_congr rfl fun e _ => ?_)
    refine congrArg (· * halfMat W.2 (reg b) (e,y₂) (z₂,j)) ?_
    refine (half_entry b Z.2 hb (reg b) h y₁ z₁ e).trans (Finset.sum_congr rfl fun g _ => ?_)
    rw [reg_basis b hb]
  simp only [e,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [combine_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  change _ = (t.mulCoeff g e h : L) * (coMat b Z.2 t g y₁ z₁ *
    ∑ j : ι, halfMat W.2 (reg b) (e,y₂) (z₂,j) * (t.unitCoeff j : L))
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The tensor product of Z(C) is the tensor product of Yetter–Drinfeld modules. -/
def tensorIso (Z W : Center (RepCat L H)) : LeanK6.Simple.Iso (letterOf b hb (Z ⊗ W))
    (Letter.tensor b hb (read_valid b hb) (letterOf b hb Z) (letterOf b hb W)) :=
  sameLetter b (congrArg Action.mat (toAct_pair b hb _ _)) (funext (co_tensor b hb Z W))

/-- The unit object of Z(C). -/
def unitIso : LeanK6.Simple.Iso (letterOf b hb (𝟙_ (Center (RepCat L H))))
    (Letter.empty b hb (read_valid b hb)) :=
  sameLetter b (funext fun h => Rep.unit_apply (K := L) (b h)) (funext fun h => by
    ext u v
    change ∑ j : ι, halfMat (𝟙_ (Center (RepCat L H))).2 (reg b) (h,u) (v,j) *
      (t.unitCoeff j : L) = (t.unitCoeff h : L) * (1 : Matrix Unit Unit L) u v
    have e (j : ι) : halfMat (𝟙_ (Center (RepCat L H))).2 (reg b) (h,u) (v,j) =
        if h = j then 1 else 0 := by
      change (Rep.shift L (Equiv.prodPUnit ι).symm * Rep.shift L (Equiv.punitProd ι)) (h,u) (v,j) = _
      rw [Rep.shift_mul]
      rfl
    rw [show (1 : Matrix Unit Unit L) u v = 1 from rfl,mul_one]
    simp only [e,ite_mul,one_mul,zero_mul]
    simp)
end LeanK6.Statements.Fusion
