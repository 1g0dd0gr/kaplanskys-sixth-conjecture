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
public import LeanK6.InvariantTensors.StructureConstants.Preserve
public import LeanK6.InvariantTensors.StructureConstants.Classes
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
The two equal constituents in powers of a simple give monic equations over the
trivalent-gauge matrix entries, also outside the kernel.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Structure.Shape
open LeanK6.Rigidity LeanK6.Rigidity.Rules LeanK6.IntegralTensors.Orbit Polynomial
variable {S k : Type} [Fintype S] [DecidableEq S] [Field k] (D : Shape S) (F : Rules S)

abbrev ScalarWitness (k : Type) [Field k] := {z : S → kˣ // D.Preserves z}
def signedUnit (e : Bool) (u : kˣ) : kˣ := if e then u else u⁻¹
def scalarCoordinate (p : S × Bool) (z : D.ScalarWitness k) : k := (signedUnit p.2 (z.val p.1) : kˣ)
def scalarGaugeImage : Subalgebra k (D.ScalarWitness k → k) :=
  Algebra.adjoin k (Set.range (fun j : GaugeIndex F.n => fun z : D.ScalarWitness k => F.scalar z.val j))
def scalarSourceOverImage : Subalgebra (D.scalarGaugeImage F (k := k)) (D.ScalarWitness k → k) :=
  Algebra.adjoin _ (Set.range (D.scalarCoordinate (k := k)))

private theorem step_mem (a b c : S) (hc : 0 < F.n (b,a,c)) (e : Bool) :
    (fun z : D.ScalarWitness k =>
      ((signedUnit e (z.val b) * signedUnit e (z.val a) / signedUnit e (z.val c) : kˣ) : k))
      ∈ D.scalarGaugeImage F := by
  let i : Fin (F.n (b,a,c)) := ⟨0,hc⟩
  have h : (fun z : D.ScalarWitness k => F.scalar z.val ⟨(b,a,c),e,i,i⟩) ∈ D.scalarGaugeImage F :=
    Algebra.subset_adjoin ⟨_,rfl⟩
  convert h using 1
  funext z
  cases e <;> simp [scalar,signedUnit,ratio,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]

/-- The same repeated constituent supplies one exponent for the scalar and its inverse. -/
theorem scalarCoordinate_power (a : S) :
    ∃ m : ℕ, 0 < m ∧ m ≤ Fintype.card S ∧ ∀ e : Bool,
      (D.scalarCoordinate (k := k) (a,e))^m ∈ D.scalarGaugeImage F := by
  classical
  let next (b : S) := Classical.choose (F.has_output b a)
  let path (n : ℕ) : S := Nat.rec (motive := fun _ => S) a (fun _ b => next b) n
  have hs (n : ℕ) : 0 < F.n (path n,a,path (n+1)) :=
    Classical.choose_spec (F.has_output (path n) a)
  let prod (e : Bool) (i m : ℕ) (z : D.ScalarWitness k) : k :=
    ((signedUnit e (z.val (path i)) * signedUnit e (z.val a)^m /
      signedUnit e (z.val (path (i+m))) : kˣ) : k)
  have hp (e : Bool) (i m : ℕ) : prod e i m ∈ D.scalarGaugeImage F := by
    induction m with
    | zero =>
      convert (D.scalarGaugeImage F (k := k)).one_mem using 1
      funext z
      simp [prod]
    | succ n ih =>
      have hh := (D.scalarGaugeImage F (k := k)).mul_mem ih
        (D.step_mem F a (path (i+n)) (path (i+n+1)) (hs (i+n)) e)
      convert hh using 1
      funext z
      simp [Nat.add_assoc,prod,Pi.mul_apply,pow_succ,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
  obtain ⟨u,v,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card S + 1) => path i.val) (by simp)
  have done (i j : Fin (Fintype.card S + 1)) (hlt : i.val < j.val) (hh : path i.val = path j.val) :
      ∃ m : ℕ, 0 < m ∧ m ≤ Fintype.card S ∧ ∀ e : Bool,
        (D.scalarCoordinate (k := k) (a,e))^m ∈ D.scalarGaugeImage F := by
    refine ⟨j.val-i.val,by omega,by omega,fun e => ?_⟩
    convert hp e i.val (j.val-i.val) using 1
    funext z
    simp [prod,Pi.pow_apply,scalarCoordinate,show i.val+(j.val-i.val)=j.val by omega,hh,
      div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h|h
  · exact done u v h he
  · exact done v u h he.symm

theorem scalarCoordinate_monic (p : S × Bool) :
    ∃ m : ℕ, 0 < m ∧ m ≤ Fintype.card S ∧
      ∃ c : D.scalarGaugeImage F (k := k),
        (X^m - C c).Monic ∧ aeval (D.scalarCoordinate (k := k) p) (X^m - C c) = 0 := by
  obtain ⟨m,hm,hb,h⟩ := D.scalarCoordinate_power (k := k) F p.1
  let c : D.scalarGaugeImage F (k := k) := ⟨D.scalarCoordinate p ^ m,h p.2⟩
  exact ⟨m,hm,hb,c,monic_X_pow_sub_C c hm.ne',by simp [c]⟩

theorem scalarSource_finite :
    Module.Finite (D.scalarGaugeImage F (k := k)) (D.scalarSourceOverImage F (k := k)) := by
  apply Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _)
  rintro _ ⟨p,rfl⟩
  obtain ⟨m,_,_,c,hm,h⟩ := D.scalarCoordinate_monic (k := k) F p
  exact ⟨X^m-C c,hm,h⟩

/-- The coordinate algebra over the ground field of scalars that fix the unit and preserve
duals. -/
def scalarCoordinatesOverField : Subalgebra k (D.ScalarWitness k → k) :=
  Algebra.adjoin k (Set.range (D.scalarCoordinate (k := k)))

theorem scalarGaugeImage_le : D.scalarGaugeImage F (k := k) ≤ D.scalarCoordinatesOverField := by
  apply Algebra.adjoin_le
  rintro _ ⟨⟨⟨a,b,c⟩,e,i,j⟩,rfl⟩
  let B := D.scalarCoordinatesOverField (k := k)
  have gen (l : S) (t : Bool) : D.scalarCoordinate (l,t) ∈ B := Algebra.subset_adjoin ⟨_,rfl⟩
  change (fun z : D.ScalarWitness k => F.scalar z.val ⟨(a,b,c),e,i,j⟩) ∈ B
  by_cases h : i = j
  · subst j
    cases e with
    | true =>
      convert B.mul_mem (B.mul_mem (gen a true) (gen b true)) (gen c false) using 1
      funext z
      simp [Rules.scalar,ratio,scalarCoordinate,signedUnit,div_eq_mul_inv]
    | false =>
      convert B.mul_mem (B.mul_mem (gen a false) (gen b false)) (gen c true) using 1
      funext z
      simp [Rules.scalar,ratio,scalarCoordinate,signedUnit,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
  · convert B.zero_mem using 1
    funext z
    simp [Rules.scalar,Matrix.one_apply,h]

theorem scalarSource_is_actual :
    (D.scalarSourceOverImage F (k := k)).restrictScalars k = D.scalarCoordinatesOverField := by
  apply le_antisymm
  · intro a h
    change a ∈ Algebra.adjoin (D.scalarGaugeImage F (k := k)) (Set.range (D.scalarCoordinate (k := k))) at h
    induction h using Algebra.adjoin_induction with
    | mem a ha => exact Algebra.subset_adjoin ha
    | algebraMap r => exact D.scalarGaugeImage_le F r.property
    | add a b _ _ ha hb => exact (D.scalarCoordinatesOverField (k := k)).add_mem ha hb
    | mul a b _ _ ha hb => exact (D.scalarCoordinatesOverField (k := k)).mul_mem ha hb
  · exact Algebra.adjoin_le fun _ h => Algebra.subset_adjoin h

private theorem equal_on_scalar_image (u v : D.ScalarWitness k)
    (he : F.scalar u.val = F.scalar v.val) {f : D.ScalarWitness k → k}
    (hf : f ∈ D.scalarGaugeImage F) : f u = f v := by
  change f ∈ Algebra.adjoin k (Set.range (fun j : GaugeIndex F.n =>
    fun z : D.ScalarWitness k => F.scalar z.val j)) at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf => obtain ⟨j,rfl⟩ := hf; exact congrFun he j
  | algebraMap r => rfl
  | add x y _ _ hx hy => exact congrArg₂ (· + ·) hx hy
  | mul x y _ _ hx hy => exact congrArg₂ (· * ·) hx hy

/-- On the kernel the exponent is independent of z and bounds the order of every element. -/
theorem scalarCoordinate_kernel_bound (a : S) :
    ∃ m : ℕ, 0 < m ∧ m ≤ Fintype.card S ∧
      ∀ z : D.ScalarWitness k, F.scalar z.val = identity F.n k → (z.val a)^m = 1 := by
  obtain ⟨m,hm,hb,hp⟩ := D.scalarCoordinate_power (k := k) F a
  let u : D.ScalarWitness k := ⟨fun _ => 1,by constructor <;> simp⟩
  have h1 : F.scalar u.val = identity F.n k := by
    funext ⟨l,b,i,j⟩
    cases b <;> simp [Rules.scalar,Rules.ratio,u,identity]
  refine ⟨m,hm,hb,fun z hz => ?_⟩
  have h := D.equal_on_scalar_image F z u (hz.trans h1.symm) (hp true)
  apply Units.ext
  simpa [Pi.pow_apply,scalarCoordinate,u,signedUnit] using h
end LeanK6.Structure.Shape
