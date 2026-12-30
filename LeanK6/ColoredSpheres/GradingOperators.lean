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

public import LeanK6.ColoredSpheres.RelativeHomology.HighLocal

@[expose] public section

/-!
# The scaling operators on the Hochschild complex with central entries

An automorphism f of B which restricts to g on R acts on C_n(R,B), compatibly
with the boundary and with the insertion C_n(R,B) → C_n(B,B). Used for the
multigrading of Proposition 3.5 in `LeanK6/ColoredSpheres/DiskInvariants.lean`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace LeanK6.Statements.Grading
open Module LinearMap TensorProduct
open LeanK6.ColoredSpheres.Bar LeanK6.PeriodMaps.Unpack
open scoped LeanK6.ColoredSpheres.Bar
attribute [local instance low] coeffCommutes tensModule
universe u v
variable {k : Type u} {R B : Type v} [Field k] [CommRing R] [Ring B]
  [Algebra k R] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
  (f : B →ₐ[k] B) (g : R →ₐ[k] R)

def tmap : ∀ n, (tail k R B n).V →ₗ[k] (tail k R B n).V
  | 0 => f.toLinearMap
  | n+1 => TensorProduct.map g.toLinearMap (tmap n)

theorem tmap_zero (x : B) : tmap (R:=R) f g 0 x = f x := rfl
theorem tmap_succ (n : ℕ) (r : R) (x : (tail k R B n).V) :
    tmap f g (n+1) (r ⊗ₜ[k] x) = g r ⊗ₜ[k] tmap f g n x := TensorProduct.map_tmul _ _ _ _

variable (hg : ∀ r, algebraMap R B (g r) = f (algebraMap R B r))
include hg

theorem tmap_left (n : ℕ) (r : R) (x : (tail k R B n).V) :
    tmap f g n ((tail k R B n).L r x) = (tail k R B n).L (g r) (tmap f g n x) := by
  cases n with
  | zero =>
    change f (algebraMap R B r * x) = algebraMap R B (g r) * f x
    rw [map_mul,hg]
  | succ n =>
    change R ⊗[k] (tail k R B n).V at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul a z => rw [tail_left,tmap_succ,tmap_succ,tail_left,map_mul]

omit hg in
theorem tmap_right (n : ℕ) (b : Bᵐᵒᵖ) (x : (tail k R B n).V) :
    tmap f g n ((tail k R B n).Rg b x) =
      (tail k R B n).Rg (MulOpposite.op (f b.unop)) (tmap f g n x) := by
  induction n with
  | zero => exact map_mul f x b.unop
  | succ n ih =>
    change R ⊗[k] (tail k R B n).V at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul a z => rw [tail_right,tmap_succ,tmap_succ,tail_right,ih]

theorem tmap_d (n : ℕ) (x : (tail k R B (n+1)).V) :
    tailD k R B n (tmap f g (n+1) x) = tmap f g n (tailD k R B n x) := by
  induction n with
  | zero =>
    change R ⊗[k] B at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul r b =>
      rw [tmap_succ,tailD_zero]
      refine Eq.trans ?_ (congrArg (tmap f g 0) (tailD_zero (k:=k) r b)).symm
      rw [Algebra.smul_def,Algebra.smul_def,tmap_zero,tmap_zero,map_mul,hg]
  | succ n ih =>
    change R ⊗[k] (tail k R B (n+1)).V at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul r z => rw [tmap_succ,tailD_succ,tailD_succ,map_sub,tmap_left f g hg,ih,tmap_succ]

omit hg in
theorem tmap_ins (hg : ∀ r, algebraMap R B (g r) = f (algebraMap R B r))
    (n : ℕ) (x : (tail k R B n).V) :
    ins k R B n (tmap f g n x) = applyAll f n (ins k R B n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change R ⊗[k] (tail k R B n).V at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul r z => rw [tmap_succ,ins_tmul,ins_tmul,applyAll_step,ih,hg]

omit hg
def rmap (n : ℕ) : RelWord k R B (n+1) →ₗ[k] RelWord k R B (n+1) :=
  TensorProduct.map f.toLinearMap (tmap f g n)

theorem rmap_tmul (n : ℕ) (a : B) (x : (tail k R B n).V) :
    rmap f g n (a ⊗ₜ[k] x : B ⊗[k] (tail k R B n).V) =
      (f a ⊗ₜ[k] tmap f g n x : B ⊗[k] (tail k R B n).V) := TensorProduct.map_tmul _ _ _ _

theorem rel_ind {n : ℕ} {P : RelWord k R B (n+1) → Prop} (x : RelWord k R B (n+1))
    (ha : ∀ x y, P x → P y → P (x+y))
    (ht : ∀ (a : B) (z : (tail k R B n).V), P (a ⊗ₜ[k] z : B ⊗[k] (tail k R B n).V)) : P x := by
  change B ⊗[k] (tail k R B n).V at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => exact ha _ _ hx hy
  | tmul a z => exact ht a z

theorem rmap_act (n : ℕ) (a : B) (b : Bᵐᵒᵖ) (x : RelWord k R B (n+1)) :
    rmap f g n ((a ⊗ₜ[k] b) • x) = (f a ⊗ₜ[k] MulOpposite.op (f b.unop)) • rmap f g n x := by
  induction x using rel_ind with
  | ha x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]
  | ht c z =>
    rw [rmap_tmul]
    refine (congrArg (rmap f g n) ((rel k R B (n+1)).act a b _)).trans ?_
    refine Eq.trans ?_ ((rel k R B (n+1)).act _ _ _).symm
    rw [rel_right,rel_left,rel_right,rel_left,rmap_tmul,map_mul,tmap_right]

include hg in
theorem rmap_d (n : ℕ) (x : RelWord k R B (n+2)) :
    relD k R B (n+1) (rmap f g (n+1) x) = rmap f g n (relD k R B (n+1) x) := by
  change relRaw k R B (n+1) _ = rmap f g n (relRaw k R B (n+1) x)
  induction x using rel_ind with
  | ha x y hx hy =>
    simp only [map_add]
    exact congrArg₂ (· + ·) hx hy
  | ht a z =>
    change R ⊗[k] (tail k R B n).V at z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [TensorProduct.tmul_add]
      refine (congrArg (relRaw k R B (n+1)) (map_add (rmap f g (n+1)) _ _)).trans ?_
      exact (map_add (relRaw k R B (n+1)) _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans ((map_add (rmap f g n) _ _).symm.trans
          (congrArg (rmap f g n) (map_add (relRaw k R B (n+1)) _ _).symm)))
    | tmul r y =>
      rw [rmap_tmul,tmap_succ,relRaw_succ,relRaw_succ]
      refine Eq.trans ?_ (map_sub (rmap f g n) _ _).symm
      rw [rmap_tmul,rmap_tmul]
      have h := tmap_d f g hg n (r ⊗ₜ[k] y)
      rw [tmap_succ] at h
      rw [h,Algebra.smul_def,Algebra.smul_def,map_mul,hg]

theorem rmap_ins (hg : ∀ r, algebraMap R B (g r) = f (algebraMap R B r))
    (n : ℕ) (x : RelWord k R B (n+1)) :
    insertion k R B (n+1) (rmap f g n x) = applyAll f (n+1) (insertion k R B (n+1) x) := by
  change insertRaw k R B (n+1) _ = applyAll f (n+1) (insertRaw k R B (n+1) x)
  induction x using rel_ind with
  | ha x y hx hy =>
    refine (congrArg (insertRaw k R B (n+1)) (map_add (rmap f g n) _ _)).trans ?_
    exact (map_add (insertRaw k R B (n+1)) _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans ((map_add (applyAll f (n+1)) _ _).symm.trans
        (congrArg (applyAll f (n+1)) (map_add (insertRaw k R B (n+1)) _ _).symm)))
  | ht a z =>
    rw [rmap_tmul,insert_tmul,insert_tmul,applyAll_step,tmap_ins f g hg]

/-- The action on chains with coefficients in B. -/
def smap (n : ℕ) : Tens k (B ⊗[k] Bᵐᵒᵖ) B (RelWord k R B (n+1)) →ₗ[k]
    Tens k (B ⊗[k] Bᵐᵒᵖ) B (RelWord k R B (n+1)) :=
  (bal k _ _ _).mapQ (bal k _ _ _) (TensorProduct.map f.toLinearMap (rmap f g n)) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,t,x,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap]
    induction t using TensorProduct.inductionOn with
    | add s t hs ht =>
      have e : (MulOpposite.op (s+t) • u) ⊗ₜ[k] x - u ⊗ₜ[k] ((s+t) • x) =
          ((MulOpposite.op s • u) ⊗ₜ[k] x - u ⊗ₜ[k] (s • x)) +
          ((MulOpposite.op t • u) ⊗ₜ[k] x - u ⊗ₜ[k] (t • x)) := by
        rw [MulOpposite.op_add,add_smul,add_smul,TensorProduct.add_tmul,TensorProduct.tmul_add]
        abel
      rw [e,map_add]
      exact Submodule.add_mem _ hs ht
    | tmul a b =>
      rw [map_sub,TensorProduct.map_tmul,TensorProduct.map_tmul,rmap_act]
      refine Submodule.subset_span ⟨f u,f a ⊗ₜ[k] MulOpposite.op (f b.unop),rmap f g n x,?_⟩
      congr 2
      have h1 := coeff_act (k:=k) a b.unop u
      have h2 := coeff_act (k:=k) (f a) (f b.unop) (f u)
      rw [MulOpposite.op_unop] at h1
      change _ = f _
      rw [h1,h2,map_mul,map_mul])

theorem smap_pure (n : ℕ) (u : B) (x : RelWord k R B (n+1)) :
    smap f g n ((bal k _ _ _).mkQ (u ⊗ₜ[k] x)) = (bal k _ _ _).mkQ (f u ⊗ₜ[k] rmap f g n x) := by
  rw [smap,Submodule.mkQ_apply,Submodule.mapQ_apply,TensorProduct.map_tmul]
  rfl

theorem tens_ind {A : Type v} [AddCommGroup A] [Module k A] [Module (B ⊗[k] Bᵐᵒᵖ) A]
    {P : Tens k (B ⊗[k] Bᵐᵒᵖ) B A → Prop} (x : Tens k (B ⊗[k] Bᵐᵒᵖ) B A)
    (ha : ∀ x y, P x → P y → P (x+y))
    (ht : ∀ (u : B) (z : A), P ((bal k _ _ _).mkQ (u ⊗ₜ[k] z))) : P x := by
  obtain ⟨y,rfl⟩ := (bal k (B ⊗[k] Bᵐᵒᵖ) B A).mkQ_surjective x
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact ha _ _ hx hy
  | tmul u z => exact ht u z

include hg in
theorem smap_d (n : ℕ) (y : Tens k (B ⊗[k] Bᵐᵒᵖ) B (RelWord k R B (n+2))) :
    tens k B (relD k R B (n+1)) (smap f g (n+1) y) =
      smap f g n (tens k B (relD k R B (n+1)) y) := by
  induction y using tens_ind with
  | ha x y hx hy => simp only [map_add,hx,hy]
  | ht u z => rw [smap_pure,tens_pure,tens_pure,smap_pure,rmap_d f g hg]

include hg in
theorem smap_ins (n : ℕ) (y : Tens k (B ⊗[k] Bᵐᵒᵖ) B (RelWord k R B (n+2))) :
    tens k B (insertion k R B (n+2)) (smap f g (n+1) y) =
      synchronized f n (tens k B (insertion k R B (n+2)) y) := by
  induction y using tens_ind with
  | ha x y hx hy =>
    refine (congrArg (tens k B (insertion k R B (n+2))) (map_add (smap f g (n+1)) x y)).trans ?_
    rw [map_add,hx,hy,map_add]
    exact (map_add (synchronized f n) _ _).symm
  | ht u z =>
    rw [smap_pure,tens_pure,tens_pure,rmap_ins f g hg]
    exact (synchronized_pure f n u _).symm

/-- The operator on HH₃(B,B). -/
def hmap : Module.End k (targetHH k R B 3) :=
  (targetBound k B 3).mapQ (targetBound k B 3)
    (((synchronized f 2).comp (targetCycles k B 3).subtype).codRestrict _ (by
      intro z
      have hz : tens k B (differential k B 3) z.val = 0 := z.property
      rw [mem_ker,comp_apply,Submodule.subtype_apply]
      exact (synchronized_boundary f 1 z.val).trans ((congrArg _ hz).trans (map_zero _)))) (by
    intro z hz
    change z.val ∈ range (tens k B (differential k B 4)) at hz
    change synchronized f 2 z.val ∈ range (tens k B (differential k B 4))
    obtain ⟨y,hy⟩ := hz
    exact ⟨synchronized f 3 y,(synchronized_boundary f 2 y).trans (congrArg _ hy)⟩)

include hg in
theorem hmap_range (x : targetHH k R B 3) (hx : x ∈ range (centralMap k R B 3)) :
    hmap (R:=R) f x ∈ range (centralMap k R B 3) := by
  obtain ⟨w,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := (sourceBound k R B 3).mkQ_surjective w
  have hy : tens k B (relD k R B 3) y.val = 0 := y.property
  let y' : sourceCycles k R B 3 := ⟨smap f g 3 y.val,by
    rw [mem_ker,smap_d f g hg 2,hy,map_zero]⟩
  refine ⟨(sourceBound k R B 3).mkQ y',?_⟩
  change (targetBound k B 3).mkQ (cycles k R B 3 y') = (targetBound k B 3).mkQ _
  exact congrArg _ (Subtype.ext (smap_ins f g hg 2 y.val))

end LeanK6.Statements.Grading
