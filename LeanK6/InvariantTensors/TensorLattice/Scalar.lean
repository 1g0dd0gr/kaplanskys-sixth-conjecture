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

public import LeanK6.InvariantTensors.TensorLattice.Mixed

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.TensorLattice
open LeanK6.IntegralTensors LeanK6.IntegralTensors.Orbit
open LeanK6.GroundField Module
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {I J k : Type*} [Field k] {V : I → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] {d : I → ℕ}

variable (E : Type*) [Field E] [Algebra k E]

abbrev extended (k E : Type*) [Field k] [Field E] [Algebra k E] {I : Type*}
    (V : I → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] :=
  fun i => E ⊗[k] V i

def extendedBases (b : SetOfBases k d V) : SetOfBases E d (extended k E V) :=
  fun i => (b i).baseChange E

def extendDual {M : Type*} [AddCommGroup M] [Module k M] (f : Dual k M) :
    Dual E (E ⊗[k] M) :=
  (TensorProduct.AlgebraTensorModule.rid k E E).toLinearMap.comp (f.baseChange E)

@[simp] theorem extendDual_one {M : Type*} [AddCommGroup M] [Module k M] (f : Dual k M) (x : M) :
    extendDual E f (1 ⊗ₜ[k] x) = algebraMap k E (f x) := by
  simp only [extendDual,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearMap.baseChange_tmul,
    TensorProduct.AlgebraTensorModule.rid_tmul,Algebra.smul_def,mul_one]

def extension (b : SetOfBases k d V) (s t : List I) :
    E ⊗[k] Mixed k V s t ≃ₗ[E] Mixed E (extended k E V) s t :=
  ((basis b s t).baseChange E).equiv (basis (extendedBases E b) s t) (Equiv.refl _)

private theorem matching_coordinates {A B T : Type*} [AddCommMonoid A] [AddCommMonoid B]
    [Module E A] [Module E B] (b : Basis T E A) (c : Basis T E B) (z : A) (u : T) :
    c.repr (b.equiv c (Equiv.refl T) z) u = b.repr z u := by
  classical
  have h : (c.coord u).comp (b.equiv c (Equiv.refl T)).toLinearMap = b.coord u := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,Basis.equiv_apply,Equiv.refl_apply,
      Basis.coord_apply,Basis.repr_self_apply]
  exact LinearMap.congr_fun h z

theorem repr_extension (b : SetOfBases k d V) (s t : List I) (x : Mixed k V s t)
    (q : WordIndex d t × WordIndex d s) :
    (basis (extendedBases E b) s t).repr (extension E b s t (1 ⊗ₜ[k] x)) q =
      algebraMap k E ((basis b s t).repr x q) := by
  refine (matching_coordinates E ((basis b s t).baseChange E)
    (basis (extendedBases E b) s t) (1 ⊗ₜ[k] x) q).trans ?_
  rw [Basis.baseChange_repr_tmul,Algebra.smul_def,mul_one]

theorem extension_simple (b : SetOfBases k d V) (s t : List I)
    (x : ∀ a : Fin t.length, V (t.get a)) (f : ∀ a : Fin s.length, Dual k (V (s.get a))) :
    extension E b s t (1 ⊗ₜ[k] simple s t x f) =
      simple s t (V := extended k E V) (fun i => 1 ⊗ₜ[k] x i) (fun i => extendDual E (f i)) := by
  apply (basis (extendedBases E b) s t).ext_elem
  intro q
  rw [repr_extension,repr_simple,repr_simple]
  simp only [extendedBases,Basis.baseChange_repr_tmul,Algebra.smul_def,mul_one,map_mul,
    map_prod,Basis.baseChange_apply,extendDual_one]

theorem extension_eq (b : SetOfBases k d V) {m : I → ℕ} (c : SetOfBases k m V) (s t : List I) :
    extension E b s t = extension E c s t := by
  have h : (extension E b s t).toLinearMap = (extension E c s t).toLinearMap := by
    apply ((basis b s t).baseChange E).ext
    intro q
    rw [LinearEquiv.coe_toLinearMap,LinearEquiv.coe_toLinearMap,Basis.baseChange_apply,basis_apply,
      extension_simple,extension_simple]
  exact LinearEquiv.ext (fun x => LinearMap.congr_fun h x)

variable [∀ i, FiniteDimensional k (V i)]

def baseChange (k E : Type*) [Field k] [Field E] [Algebra k E] {I : Type*} (V : I → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
    (s t : List I) : E ⊗[k] Mixed k V s t ≃ₗ[E] Mixed E (extended k E V) s t :=
  extension E (fun i => Module.finBasis k (V i)) s t

theorem baseChange_simple (s t : List I) (x : ∀ a : Fin t.length, V (t.get a))
    (f : ∀ a : Fin s.length, Dual k (V (s.get a))) :
    baseChange k E V s t (1 ⊗ₜ[k] simple s t x f) =
      simple s t (V := extended k E V) (fun i => 1 ⊗ₜ[k] x i) (fun i => extendDual E (f i)) :=
  extension_simple E _ s t x f

def extendTuple (s t : J → List I) (x : ∀ j, Mixed k V (s j) (t j)) :
    ∀ j, Mixed E (extended k E V) (s j) (t j) :=
  fun j => baseChange k E V (s j) (t j) (1 ⊗ₜ[k] x j)

theorem coordinates_extend (b : SetOfBases k d V) (s t : J → List I)
    (x : ∀ j, Mixed k V (s j) (t j)) :
    coordinates (extendedBases E b) s t (extendTuple E s t x) =
      algebraMap k E ∘ coordinates b s t x := by
  funext y
  simp only [coordinates,extendTuple,baseChange,Function.comp_apply]
  rw [extension_eq E _ b,repr_extension]

end LeanK6.Divisibility.TensorLattice
end
