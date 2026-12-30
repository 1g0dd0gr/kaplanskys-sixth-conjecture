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

public import LeanK6.LinkInvariants.RibbonTangles.BraidClosure.Rep
public import LeanK6.LinkInvariants.RibbonTangles.BraidClosure.Cross
public import LeanK6.ColoredSpheres.RibbonOperators.CrossWord
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import LeanK6.ColoredSpheres.RibbonOperators.Loops

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 160000

/-! # Tensor words on simple objects -/
noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4500
namespace LeanK6.IntegralTensors.RegularMeridian
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField (SplitAlg BlockIx splitBasis)
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid
open LeanK6.TraceBounds.AntipodeTrace LeanK6.RegularTrace
variable {K J : Type*} [Field K] [Ring J] [HopfAlgebra K J]
variable (T : Crossing K J)
local notation "S" => antipode K (A:=J)
local notation "ε" => counit (R:=K) (A:=J)

inductive Code (n : ℕ) where
  | atom : Fin n → Code n
  | unit : Code n
  | tensor : Code n → Code n → Code n

namespace Code
variable {n : ℕ} {d : Fin n → ℕ} (ρ : J ≃ₐ[K] SplitAlg K d)

structure Carrier where
  base : Type
  [fin : Fintype base]
  [deq : DecidableEq base]
attribute [instance] Carrier.fin Carrier.deq

def model (d : Fin n → ℕ) : Code n → Carrier
  | .atom i => { base := Fin (d i) }
  | .unit => { base := Unit }
  | .tensor a b => { base := (a.model d).base × (b.model d).base }

abbrev B (d : Fin n → ℕ) (a : Code n) := (a.model d).base

def simple (i : Fin n) : J →ₐ[K] Matrix (Fin (d i)) (Fin (d i)) K :=
  (Pi.evalAlgHom K (fun i => Matrix (Fin (d i)) (Fin (d i)) K) i).comp ρ.toAlgHom

def rep : ∀ x : Code n, J →ₐ[K] Matrix (B d x) (B d x) K
  | .atom i => simple ρ i
  | .unit => Rep.unit K J
  | .tensor a b => Rep.pair (rep a) (rep b)

end Code
end LeanK6.IntegralTensors.RegularMeridian
end

/-!
# Positive words and braid operators
-/
noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4500
namespace LeanK6.IntegralTensors.RegularMeridian
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField (SplitAlg BlockIx splitBasis)
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid
open LeanK6.TraceBounds.AntipodeTrace LeanK6.RegularTrace
variable {K J : Type*} [Field K] [Ring J] [HopfAlgebra K J]
variable (T : Crossing K J)
local notation "S" => antipode K (A:=J)
local notation "ε" => counit (R:=K) (A:=J)
open scoped Kronecker Matrix
namespace BraidClosure
variable {n : ℕ} {d : Fin n → ℕ} (ρ : J ≃ₐ[K] SplitAlg K d)

/-- The only arithmetic inputs used by the algebraic proof of Alexander's
theorem. Framing factors produced by the turn formulas are themselves
partially closed braid operators. -/
structure Closures (ρ : J ≃ₐ[K] SplitAlg K d) (T : Crossing K J)
    (Allowed : K → Prop) : Prop where
  zero : Allowed 0
  add : ∀ {x y}, Allowed x → Allowed y → Allowed (x+y)
  closed : ∀ q (g : (RibbonOperators.word ρ q).X ≃ₗ[K] (RibbonOperators.word ρ q).X),
    RibbonOperators.Moves ρ T (p:=q) (q:=q) g → Allowed (LinearMap.trace K _ g.toLinearMap)

theorem Closures.sum {Allowed : K → Prop} (h : Closures ρ T Allowed)
    {ι : Type*} [Fintype ι] (f : ι → K) (hf : ∀ i, Allowed (f i)) :
    Allowed (∑ i, f i) :=
  Finset.sum_induction _ _ (fun _ _ hx hy => h.add hx hy) h.zero (fun i _ => hf i)

inductive Pos (n : ℕ) where
  | nil
  | atom (i : Fin n)
  | join (x y : Pos n)

namespace Pos
instance : One (Pos n) := ⟨.nil⟩
instance : Mul (Pos n) := ⟨.join⟩

def term : Pos n → Code n
  | .nil => .unit
  | .atom i => .atom i
  | .join x y => .tensor x.term y.term

abbrev V (d : Fin n → ℕ) (x : Pos n) := Code.B d x.term
abbrev Mat (d : Fin n → ℕ) (K : Type*) (x y : Pos n) := Matrix (V d y) (V d x) K
abbrev act (x : Pos n) := Code.rep ρ x.term

inductive Plain (ρ : J ≃ₐ[K] SplitAlg K d) (T : Crossing K J) :
    {x y : Pos n} → Mat d K x y → Prop where
  | id (x : Pos n) : Plain ρ T (x:=x) (y:=x) 1
  | trans {x y z : Pos n} {a : Mat d K x y} {b : Mat d K y z} :
      Plain ρ T a → Plain ρ T b → Plain ρ T (b * a)
  | prod {x y z w : Pos n} {a : Mat d K x y} {b : Mat d K z w} :
      Plain ρ T a → Plain ρ T b → Plain ρ T (x:=x*z) (y:=y*w) (a ⊗ₖ b)
  | left (x : Pos n) : Plain ρ T (x:=1*x) (y:=x) (Rep.shift K (Equiv.punitProd (V d x)))
  | left' (x : Pos n) : Plain ρ T (x:=x) (y:=1*x) (Rep.shift K (Equiv.punitProd (V d x)).symm)
  | right (x : Pos n) : Plain ρ T (x:=x*1) (y:=x) (Rep.shift K (Equiv.prodPUnit (V d x)))
  | right' (x : Pos n) : Plain ρ T (x:=x) (y:=x*1) (Rep.shift K (Equiv.prodPUnit (V d x)).symm)
  | assoc (x y z : Pos n) : Plain ρ T (x:=(x*y)*z) (y:=x*(y*z))
      (Rep.shift K (Equiv.prodAssoc (V d x) (V d y) (V d z)))
  | assoc' (x y z : Pos n) : Plain ρ T (x:=x*(y*z)) (y:=(x*y)*z)
      (Rep.shift K (Equiv.prodAssoc (V d x) (V d y) (V d z)).symm)
  | over (x y : Pos n) : Plain ρ T (x:=x*y) (y:=y*x)
      (Rep.crossing (act ρ x) (act ρ y) T)
  | under (hs : Function.Involutive S) (x y : Pos n) : Plain ρ T (x:=x*y) (y:=y*x)
      (Rep.crossing (act ρ x) (act ρ y) (T.reverse hs))

variable {ρ T}
theorem Plain.hom {x y : Pos n} {a : Mat d K x y} (ha : Plain ρ T a) :
    Rep.Hom (act ρ x) (act ρ y) a := by
  induction ha with
  | id x => exact Rep.identity _
  | trans _ _ p q => exact Rep.comp _ _ _ p q
  | prod _ _ p q => exact Rep.tensor_map _ _ _ _ p q
  | left x => exact Rep.left (act ρ x)
  | left' x => exact Rep.invert _ _ _ (Rep.left (act ρ x))
  | right x => exact Rep.right (act ρ x)
  | right' x => exact Rep.invert _ _ _ (Rep.right (act ρ x))
  | assoc x y z => exact Rep.assoc (act ρ x) (act ρ y) (act ρ z)
  | assoc' x y z => exact Rep.invert _ _ _ (Rep.assoc (act ρ x) (act ρ y) (act ρ z))
  | over x y => exact Rep.crosses T (act ρ x) (act ρ y)
  | under s x y => exact Rep.crosses _ (act ρ x) (act ρ y)

end Pos
end BraidClosure
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Flattening positive brackets to ordinary ribbon words, retaining all bases -/
noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4500
namespace LeanK6.IntegralTensors.RegularMeridian
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField (SplitAlg BlockIx splitBasis)
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid
open LeanK6.TraceBounds.AntipodeTrace LeanK6.RegularTrace
variable {K J : Type*} [Field K] [Ring J] [HopfAlgebra K J]
variable (T : Crossing K J)
local notation "S" => antipode K (A:=J)
local notation "ε" => counit (R:=K) (A:=J)
open scoped Kronecker Matrix
namespace BraidClosure
variable {n : ℕ} {d : Fin n → ℕ} (ρ : J ≃ₐ[K] SplitAlg K d)
namespace Pos
open RibbonOperators LeanK6.PeriodMaps.InvariantIntegral

def letters : Pos n → List (Fin n)
  | .nil => []
  | .atom i => [i]
  | .join x y => x.letters ++ y.letters

abbrev U (x : Pos n) := (word ρ x.letters).X
abbrev A (x : Pos n) := (word ρ x.letters).act

def basis : ∀ x : Pos n, Basis (V d x) K (U ρ x)
  | .nil => Basis.singleton Unit K
  | .atom i => (Pi.basisFun K (Fin (d i))).map (TensorProduct.rid K _).symm
  | .join x y => ((basis x).tensorProduct (basis y)).map (RibbonOperators.join ρ x.letters y.letters)

theorem basis_one : basis ρ 1 () = (1 : K) := Basis.singleton_apply Unit K ()

theorem basis_join (x y : Pos n) (i : V d x) (j : V d y) :
    basis ρ (x*y) (i,j) = joinOf (letter ρ) x.letters y.letters
      (basis ρ x i ⊗ₜ[K] basis ρ y j) := by
  change (((basis ρ x).tensorProduct (basis ρ y)).map _) (i,j) = _
  rw [Basis.map_apply,Basis.tensorProduct_apply]
  rfl

theorem basis_join_repr (x y : Pos n) (i : V d x) (j : V d y) (u : U ρ x) (v : U ρ y) :
    (basis ρ (x*y)).repr (joinOf (letter ρ) x.letters y.letters (u ⊗ₜ[K] v)) (i,j) =
    (basis ρ x).repr u i * (basis ρ y).repr v j := by
  change ((((basis ρ x).tensorProduct (basis ρ y)).map (joinOf (letter ρ) x.letters y.letters)).repr _) (i,j) = _
  rw [Basis.map_repr,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    Basis.tensorProduct_repr_tmul_apply,smul_eq_mul,mul_comm]

variable {x y z w : Pos n}

def mat (f : U ρ x →ₗ[K] U ρ y) : Mat d K x y := LinearMap.toMatrix (basis ρ x) (basis ρ y) f

theorem mat_apply (f : U ρ x →ₗ[K] U ρ y) (i : V d y) (j : V d x) :
    mat ρ f i j = (basis ρ y).repr (f (basis ρ x j)) i := LinearMap.toMatrix_apply _ _ _ i j

theorem mat_prod (f : U ρ x ≃ₗ[K] U ρ y) (g : U ρ z ≃ₗ[K] U ρ w) :
    mat ρ (x:=x*z) (y:=y*w) (mapJoin (letter ρ) f g).toLinearMap =
    mat ρ f.toLinearMap ⊗ₖ mat ρ g.toLinearMap := by
  ext ⟨i,j⟩ ⟨a,b⟩
  rw [mat_apply,Matrix.kronecker_apply,mat_apply,mat_apply]
  rw [basis_join]
  erw [mapJoin_tmul (letter ρ) f g]
  exact basis_join_repr ρ y w i j _ _

theorem mat_shift (f : U ρ x ≃ₗ[K] U ρ y) (e : V d x ≃ V d y)
    (h : ∀ i, f (basis ρ x i) = basis ρ y (e i)) :
    mat ρ f.toLinearMap = Rep.shift K e := by
  ext i j
  rw [mat_apply,LinearEquiv.coe_toLinearMap,h,Basis.repr_self,Finsupp.single_apply]
  simp only [Rep.shift,Matrix.of_apply]

end Pos
end BraidClosure
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Comparison of ordinary ribbon actions, entry by entry -/
noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4500
namespace LeanK6.IntegralTensors.RegularMeridian
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField (SplitAlg BlockIx splitBasis)
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid
open LeanK6.TraceBounds.AntipodeTrace LeanK6.RegularTrace
variable {K J : Type*} [Field K] [Ring J] [HopfAlgebra K J]
variable (T : Crossing K J)
local notation "S" => antipode K (A:=J)
local notation "ε" => counit (R:=K) (A:=J)
open scoped Kronecker Matrix
namespace BraidClosure
variable {n : ℕ} {d : Fin n → ℕ} (ρ : J ≃ₐ[K] SplitAlg K d)
namespace Pos
open RibbonOperators LeanK6.PeriodMaps.InvariantIntegral

theorem atom_action (i : Fin n) (g : J) (x : Fin (d i) → K) :
    pair (simple ρ i) trivial g (x ⊗ₜ[K] 1) = simple ρ i g x ⊗ₜ[K] 1 := by
  rw [pair_apply _ _ (ℛ K g)]
  simp only [trivial_apply,mul_one]
  exact sum_map_tmul_counit_eq (acts (simple ρ i) x) g (repr:=ℛ K g)

theorem entry_atom (i : Fin n) (g : J) (a b : Fin (d i)) :
    ((basis ρ (.atom i)).repr (A ρ (.atom i) g (basis ρ (.atom i) b))) a = ρ g i a b := by
  let B := Pi.basisFun K (Fin (d i))
  let e := (TensorProduct.rid K (Fin (d i) → K)).symm
  change ((B.map e).repr (pair (simple ρ i) trivial g (B.map e b))) a = _
  rw [Basis.map_apply,Basis.map_repr,LinearEquiv.trans_apply]
  simp only [e,TensorProduct.rid_symm_apply,atom_action,LinearEquiv.symm_symm,TensorProduct.rid_tmul,one_smul]
  rw [Pi.basisFun_repr]
  change (Matrix.toLinAlgEquiv' (ρ g i)) (Pi.basisFun _ _ b) a = _
  simp [Matrix.toLinAlgEquiv'_apply,Pi.basisFun_apply,Matrix.mulVec_single]

theorem joined_action (x y : Pos n) (g : J) (u : U ρ x) (v : U ρ y) :
    A ρ (x*y) g (joinOf (letter ρ) x.letters y.letters (u ⊗ₜ[K] v)) =
      ∑ i ∈ (ℛ K g).index, joinOf (letter ρ) x.letters y.letters
        (A ρ x ((ℛ K g).left i) u ⊗ₜ[K] A ρ y ((ℛ K g).right i) v) := by
  have h := (join_equiv (letter ρ) x.letters y.letters g (u ⊗ₜ[K] v)).symm
  erw [pair_apply _ _ (ℛ K g),map_sum] at h
  exact h

theorem entry (x : Pos n) (g : J) (a b : V d x) :
    ((basis ρ x).repr (A ρ x g (basis ρ x b))) a = act ρ x g a b := by
  induction x generalizing g with
  | nil =>
    change ((Basis.singleton Unit K).repr (trivial g (Basis.singleton Unit K b))) a = Rep.unit K J g a b
    rw [Basis.singleton_repr,Basis.singleton_apply,trivial_apply,mul_one,Rep.unit_apply]
    cases a; cases b; simp
  | atom i => exact entry_atom ρ i g a b
  | join x y hx hy =>
    obtain ⟨i,j⟩ := a
    obtain ⟨a,b⟩ := b
    change ((basis ρ (x*y)).repr (A ρ (x*y) g (basis ρ (x*y) (a,b)))) (i,j) =
      Rep.pair (act ρ x) (act ρ y) g (i,j) (a,b)
    rw [basis_join,joined_action,Rep.pair_apply _ _ (ℛ K g),map_sum,sum_apply,
      Matrix.sum_apply]
    exact Finset.sum_congr rfl (fun u _ => by
      rw [basis_join_repr,hx,hy,Matrix.kronecker_apply])

theorem joined_cross (x y : Pos n) (u : U ρ x) (v : U ρ y) :
    (RibbonOperators.cross ρ T x.letters y.letters).toLinearMap
      (joinOf (letter ρ) x.letters y.letters (u ⊗ₜ[K] v)) =
      ∑ i, joinOf (letter ρ) y.letters x.letters (A ρ y (T.r i) v ⊗ₜ[K] A ρ x (T.l i) u) := by
  refine (cross_join (letter ρ) T x.letters y.letters (u ⊗ₜ[K] v)).trans ?_
  rw [T.block_tmul,map_sum]

theorem mat_cross (x y : Pos n) :
    mat ρ (x:=x*y) (y:=y*x) (RibbonOperators.cross ρ T x.letters y.letters).toLinearMap =
    Rep.crossing (act ρ x) (act ρ y) T := by
  ext ⟨j,i⟩ ⟨a,b⟩
  rw [mat_apply,basis_join,Rep.cross_entry]
  refine (congrArg (fun t => (basis ρ (y*x)).repr t (j,i))
    (joined_cross T ρ x y (basis ρ x a) (basis ρ y b))).trans ?_
  rw [map_sum,sum_apply]
  exact Finset.sum_congr rfl (fun k _ => by
    rw [basis_join_repr ρ y x j i,entry ρ y,entry ρ x])

end Pos
end BraidClosure
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Every closed plain braid is a full trace of an ordinary ribbon loop. -/
noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4500
namespace LeanK6.IntegralTensors.RegularMeridian
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField (SplitAlg BlockIx splitBasis)
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid
open LeanK6.TraceBounds.AntipodeTrace LeanK6.RegularTrace
variable {K J : Type*} [Field K] [Ring J] [HopfAlgebra K J]
variable (T : Crossing K J)
local notation "S" => antipode K (A:=J)
local notation "ε" => counit (R:=K) (A:=J)
open scoped Kronecker Matrix
namespace BraidClosure
variable {n : ℕ} {d : Fin n → ℕ} (ρ : J ≃ₐ[K] SplitAlg K d)
namespace Pos
open RibbonOperators LeanK6.PeriodMaps.InvariantIntegral

def Realizes {x y : Pos n} (a : Mat d K x y) : Prop :=
  ∃ f : U ρ x ≃ₗ[K] U ρ y, Moves ρ T (p:=x.letters) (q:=y.letters) f ∧ mat ρ f.toLinearMap = a

theorem mat_comp (ρ : J ≃ₐ[K] SplitAlg K d) {x y z : Pos n}
    (f : U ρ x ≃ₗ[K] U ρ y) (g : U ρ y ≃ₗ[K] U ρ z) :
    mat ρ (f.trans g).toLinearMap = mat ρ g.toLinearMap * mat ρ f.toLinearMap :=
  LinearMap.toMatrix_comp (basis ρ x) (basis ρ y) (basis ρ z) g.toLinearMap f.toLinearMap

namespace Realizes
variable {ρ T} {x y z w : Pos n} {a : Mat d K x y}

theorem trans {b : Mat d K y z} (ha : Realizes T ρ a) (hb : Realizes T ρ b) :
    Realizes T ρ (b*a) := by
  obtain ⟨f,hf,rfl⟩ := ha
  obtain ⟨g,hg,rfl⟩ := hb
  exact ⟨f.trans g,hf.cat hg,mat_comp ρ f g⟩

theorem prod {b : Mat d K z w} (ha : Realizes T ρ a) (hb : Realizes T ρ b) :
    Realizes T ρ (x:=x*z) (y:=y*w) (a ⊗ₖ b) := by
  obtain ⟨f,hf,rfl⟩ := ha
  obtain ⟨g,hg,rfl⟩ := hb
  exact ⟨mapJoin (letter ρ) f g,hf.join hg,mat_prod ρ f g⟩

theorem inv {b : Mat d K y x} (ha : Realizes T ρ a) (h : b*a = 1) : Realizes T ρ b := by
  obtain ⟨f,hf,rfl⟩ := ha
  refine ⟨f.symm,hf.inv,?_⟩
  have hh : mat ρ f.toLinearMap * mat ρ f.symm.toLinearMap = 1 := by
    rw [← mat_comp,f.symm_trans_self]
    exact LinearMap.toMatrix_id _
  calc
    _ = b * mat ρ f.toLinearMap * mat ρ f.symm.toLinearMap := by rw [h,Matrix.one_mul]
    _ = b := by rw [Matrix.mul_assoc,hh,Matrix.mul_one]

variable (ρ T)
theorem left (x : Pos n) :
    Realizes T ρ (x:=1*x) (y:=x) (Rep.shift K (Equiv.punitProd (V d x))) := by
  refine ⟨LinearEquiv.refl K (U ρ x),.refl _,mat_shift ρ (x:=1*x) (y:=x) _ _ ?_⟩
  rintro ⟨⟨⟩,i⟩
  rw [basis_join,basis_one]
  change joinOf (letter ρ) [] x.letters ((1:K) ⊗ₜ[K] basis ρ x i) = basis ρ x i
  rw [join_nil,one_smul]

theorem right (x : Pos n) :
    Realizes T ρ (x:=x*1) (y:=x) (Rep.shift K (Equiv.prodPUnit (V d x))) := by
  refine ⟨_,walk_change (letter ρ) T (List.append_nil x.letters),mat_shift ρ (x:=x*1) (y:=x) _ _ ?_⟩
  rintro ⟨i,⟨⟩⟩
  rw [basis_join,basis_one]
  refine (join_right (letter ρ) x.letters (basis ρ x i) 1).trans ?_
  exact one_smul _ _

theorem assoc (x y z : Pos n) :
    Realizes T ρ (x:=(x*y)*z) (y:=x*(y*z))
      (Rep.shift K (Equiv.prodAssoc (V d x) (V d y) (V d z))) := by
  refine ⟨_,walk_change (letter ρ) T (List.append_assoc x.letters y.letters z.letters),
    mat_shift ρ (x:=(x*y)*z) (y:=x*(y*z)) _ _ ?_⟩
  rintro ⟨⟨i,j⟩,k⟩
  change _ = basis ρ (x*(y*z)) (i,(j,k))
  rw [basis_join,basis_join,basis_join,basis_join]
  exact join_assoc (letter ρ) _ _ _ (basis ρ x i) (basis ρ y j) (basis ρ z k)

theorem over (x y : Pos n) :
    Realizes T ρ (x:=x*y) (y:=y*x) (Rep.crossing (act ρ x) (act ρ y) T) :=
  ⟨_,Moves.cross ρ T x.letters y.letters,mat_cross T ρ x y⟩
end Realizes

variable {ρ T}
theorem Plain.realizes {x y : Pos n} {a : Mat d K x y} (ha : Plain ρ T a) :
    Realizes T ρ a := by
  induction ha with
  | id x => exact ⟨LinearEquiv.refl K (U ρ x),.refl _,LinearMap.toMatrix_id _⟩
  | trans _ _ p q => exact p.trans q
  | prod _ _ p q => exact p.prod q
  | left x => exact Realizes.left _ _ x
  | left' x => exact (Realizes.left T ρ x).inv (Rep.shift_shift _)
  | right x => exact Realizes.right _ _ x
  | right' x => exact (Realizes.right T ρ x).inv (Rep.shift_shift _)
  | assoc x y z => exact Realizes.assoc _ _ x y z
  | assoc' x y z => exact (Realizes.assoc T ρ x y z).inv (Rep.shift_shift _)
  | over x y => exact Realizes.over _ _ x y
  | under hs x y => exact (Realizes.over T ρ y x).inv (Rep.cross_inverse T _ _ hs)

theorem Plain.trace [CharZero K] {x : Pos n} {a : Mat d K x x}
    (ha : Plain ρ T a) (_hs : Function.Involutive S)
    {Allowed : K → Prop} (h : Closures ρ T Allowed) :
    Allowed a.trace := by
  obtain ⟨f,hf,rfl⟩ := ha.realizes
  have ht := h.closed x.letters f hf
  rw [LinearMap.trace_eq_matrix_trace _ (basis ρ x)] at ht
  exact ht

end Pos
end BraidClosure
end LeanK6.IntegralTensors.RegularMeridian
end
