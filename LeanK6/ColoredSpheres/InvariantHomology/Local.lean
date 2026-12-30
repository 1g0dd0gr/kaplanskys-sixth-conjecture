/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
/-
Modules over Bᵉ, including the augmented absolute and relative bar terms.
-/
module

public import LeanK6.ColoredSpheres.BarComplex.Localized

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology.Outside
open Module LinearMap TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
universe u v

section Fractions
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {S : Submonoid R}

theorem frac_add_same (a b : M) (s : S) :
    LocalizedModule.mk (a + b) s = LocalizedModule.mk a s + LocalizedModule.mk b s := by
  rw [LocalizedModule.mk_add_mk,← smul_add,LocalizedModule.mk_cancel_common_left]

theorem frac_zero_iff (a : M) (s : S) :
    LocalizedModule.mk a s = 0 ↔ ∃ t : S, t • a = 0 := by
  rw [← LocalizedModule.zero_mk (M:=M) (1:S), LocalizedModule.mk_eq]
  simp only [one_smul,smul_zero]
end Fractions

variable (k : Type u) {R : Type v} [Field k] [CommRing R] [Algebra k R]
  (S : Submonoid R)

/-- The two copies of R are localized separately, including cases where
the localizing submonoid has zero divisors. -/
def both : Submonoid (R ⊗[k] R) where
  carrier := {z | ∃ a b : S, z = (a:R) ⊗ₜ[k] (b:R)}
  one_mem' := ⟨1,1,Algebra.TensorProduct.one_def⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a*c,b*d,Algebra.TensorProduct.tmul_mul_tmul _ _ _ _⟩

/-- On the coefficient module the two copies act through multiplication. -/
def collapse : both k S →* S where
  toFun q := ⟨Algebra.TensorProduct.lmul' k q.val, by
    obtain ⟨a,b,eq⟩ := q.property
    rw [eq, Algebra.TensorProduct.lmul'_apply_tmul]
    exact S.mul_mem a.property b.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.val b.val)

def first (a : S) : both k S :=
  ⟨(a:R) ⊗ₜ[k] (1:R),a,1,rfl⟩

variable (B : Type v) [Ring B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
local notation "T" => B ⊗[k] Bᵐᵒᵖ
local notation "C" => R ⊗[k] R

variable (R) in
def outside : C →ₐ[k] T := Algebra.TensorProduct.map
  (IsScalarTower.toAlgHom k R B) (IsScalarTower.toAlgHom k R Bᵐᵒᵖ)

theorem central (q : C) (t : T) :
    t * outside k R B q = outside k R B q * t := by
  induction q using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,mul_add,add_mul,hx,hy]
  | tmul r s =>
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [mul_add,add_mul,hx,hy]
    | tmul a b =>
      rw [outside,Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul]
      change (a * algebraMap R B r) ⊗ₜ[k] (b * algebraMap R Bᵐᵒᵖ s) =
        (algebraMap R B r * a) ⊗ₜ[k] (algebraMap R Bᵐᵒᵖ s * b)
      rw [Algebra.commutes, Algebra.commutes]

variable (X : Type v) [AddCommGroup X] [Module (B ⊗[k] Bᵐᵒᵖ) X]

variable (R) in
@[instance_reducible] def outModule : Module C X := Module.compHom X (outside k R B).toRingHom

/-- X localized as a module over Rᵉ, retaining its full Bᵉ-action. -/
def At : Type v :=
  letI : Module C X := outModule k R B X
  LocalizedModule (both k S) X

instance : AddCommGroup (At k S B X) := by
  letI : Module C X := outModule k R B X
  exact (inferInstance : AddCommGroup (LocalizedModule (both k S) X))

variable {X}

/-- Denominator action on the numerator, before localization. -/
def act (q : both k S) (x : X) : X := outside k R B q.val • x

theorem act_first (a : S) (x : X) : act k S B (first k S a) x = den k B X (a:R) x := by
  unfold act outside first
  rw [Algebra.TensorProduct.map_tmul,map_one]
  rfl

def frac (x : X) (s : both k S) : At k S B X :=
  letI : Module C X := outModule k R B X
  LocalizedModule.mk x s

theorem casesFrac {P : At k S B X → Prop} (h : ∀ x q, P (frac k S B x q))
    (z : At k S B X) : P z := by
  let : Module C X := outModule k R B X
  exact LocalizedModule.induction_on (S:=both k S) (M:=X) (β:=P) h z

theorem frac_eq (x y : X) (p q : both k S) :
    frac k S B x p = frac k S B y q ↔
      ∃ t : both k S, act k S B t (act k S B q x) = act k S B t (act k S B p y) := by
  let : Module C X := outModule k R B X
  exact LocalizedModule.mk_eq (m:=x) (m':=y) (s:=p) (s':=q)

theorem add_frac (x y : X) (p q : both k S) :
    frac k S B x p + frac k S B y q =
      frac k S B (act k S B q x + act k S B p y) (p*q) := by
  let : Module C X := outModule k R B X
  exact LocalizedModule.mk_add_mk (m1:=x) (m2:=y) (s1:=p) (s2:=q)

theorem frac_add (x y : X) (p : both k S) :
    frac k S B (x+y) p = frac k S B x p + frac k S B y p := by
  let : Module C X := outModule k R B X
  exact frac_add_same x y p

theorem frac_zero (x : X) (p : both k S) :
    frac k S B x p = 0 ↔ ∃ q : both k S, act k S B q x = 0 := by
  let : Module C X := outModule k R B X
  exact frac_zero_iff x p

theorem zero_frac (p : both k S) : frac k S B (0:X) p = 0 := by
  let : Module C X := outModule k R B X
  exact LocalizedModule.zero_mk (M:=X) p

theorem frac_cancel (x : X) (p q : both k S) :
    frac k S B (act k S B p x) (p*q) = frac k S B x q := by
  let : Module C X := outModule k R B X
  exact LocalizedModule.mk_cancel_common_left p q x

section Action
variable (X)

def action (t : T) : At k S B X →+ At k S B X := by
  letI : Module C X := outModule k R B X
  let f : X →ₗ[C] X :=
    { toFun x := t • x
      map_add' x y := smul_add _ _ _
      map_smul' := by
        intro q x
        change t • outside k R B q • x = outside k R B q • t • x
        rw [← mul_smul, ← mul_smul, central] }
  exact (LocalizedModule.map (both k S) f).toAddMonoidHom

theorem action_frac (t : T) (x : X) (p : both k S) :
    action k S B X t (frac k S B x p) = frac k S B (t • x) p := by
  let : Module C X := outModule k R B X
  unfold action frac
  exact LocalizedModule.map_mk _ _ _ _

instance : Module T (At k S B X) where
  smul t z := action k S B X t z
  one_smul := by
    intro z
    change action k S B X 1 z = z
    induction z using casesFrac k S B with
    | h x p => rw [action_frac,one_smul]
  mul_smul := by
    intro a b z
    change action k S B X (a*b) z = action k S B X a (action k S B X b z)
    induction z using casesFrac k S B with
    | h x p => rw [action_frac,action_frac,action_frac,mul_smul]
  smul_add t := map_add (action k S B X t)
  smul_zero t := map_zero (action k S B X t)
  add_smul := by
    intro a b z
    change action k S B X (a+b) z = action k S B X a z + action k S B X b z
    induction z using casesFrac k S B with
    | h x p => rw [action_frac,action_frac,action_frac,add_smul,frac_add]
  zero_smul := by
    intro z
    change action k S B X 0 z = 0
    induction z using casesFrac k S B with
    | h x p =>
      rw [action_frac]
      exact (congrArg (fun w : X => frac k S B w p)
        (zero_smul (B ⊗[k] Bᵐᵒᵖ) x)).trans (zero_frac k S B p)

instance : Module k (At k S B X) := Module.compHom _ (algebraMap k T)

instance : IsScalarTower k T (At k S B X) :=
  IsScalarTower.of_algebraMap_smul (A := B ⊗[k] Bᵐᵒᵖ) fun _ _ => rfl

end Action

theorem smul_frac (t : T) (x : X) (p : both k S) :
    t • frac k S B x p = frac k S B (t • x) p := action_frac k S B X _ _ _

theorem ksmul_frac [Module k X] [IsScalarTower k T X] (c : k) (x : X) (p : both k S) :
    c • frac k S B x p = frac k S B (c • x) p := by
  rw [← IsScalarTower.algebraMap_smul T c, smul_frac, IsScalarTower.algebraMap_smul]

variable (X) in
def atDen (p : both k S) : X →ₗ[T] At k S B X where
  toFun x := frac k S B x p
  map_add' x y := frac_add k S B x y p
  map_smul' t x := (smul_frac k S B t x p).symm

variable {Y : Type v} [AddCommGroup Y] [Module (B ⊗[k] Bᵐᵒᵖ) Y]

def loc (f : X →ₗ[T] Y) : At k S B X →ₗ[T] At k S B Y := by
  letI : Module C X := outModule k R B X
  letI : Module C Y := outModule k R B Y
  let f₀ : X →ₗ[C] Y :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun r x => map_smul f (outside k R B r) x }
  let F : At k S B X → At k S B Y := LocalizedModule.map (both k S) f₀
  have hF (x : X) (q : both k S) : F (frac k S B x q) = frac k S B (f x) q :=
    LocalizedModule.map_mk (both k S) f₀ x q
  refine { toFun := F
           map_add' := map_add (LocalizedModule.map (both k S) f₀)
           map_smul' := ?_ }
  intro t z
  induction z using casesFrac k S B with
  | h x p => rw [smul_frac, RingHom.id_apply,hF,hF,smul_frac,map_smul]

theorem loc_frac (f : X →ₗ[T] Y) (x : X) (p : both k S) :
    loc k S B f (frac k S B x p) = frac k S B (f x) p := by
  let : Module C X := outModule k R B X
  let : Module C Y := outModule k R B Y
  unfold loc frac
  exact LocalizedModule.map_mk _ _ _ _

end Divisibility.InvariantHomology.Outside
