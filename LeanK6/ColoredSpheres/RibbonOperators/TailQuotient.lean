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

public import LeanK6.ColoredSpheres.RibbonOperators.DoubleShift
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Algebra.DirectSum.Module

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# §3.2, end of Proposition 3.3: the quotient by the image of T - id

Let T be the bimodule isomorphism of positive degree a on the tail in degrees
at least N. The image of T - id is a two-sided ideal of the nonunital algebra
given by the tail. In the quotient each vector is identified with its image
under T. Thus the quotient is finite-dimensional, it is nonzero, and its
multiplication is surjective since each vector has a representative in
arbitrarily high degree.
-/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
namespace Tails
open LeanK6.PeriodMaps.InvariantIntegral
variable {A : Type*} [Ring A] [Algebra k A]

variable {ρ : J →ₐ[k] Module.End k A} {δ : A →ₐ[k] A} {W : Submodule k A}

/-- Projections onto the graded pieces. -/
theorem components [CharZero k] (G : Generated ρ δ W) :
    ∃ c : ℕ → A →ₗ[k] A, (∀ n x, c n x ∈ W ^ n) ∧ (∀ n, ∀ x ∈ W ^ n, c n x = x) ∧
      (∀ n m, n ≠ m → ∀ x ∈ W ^ m, c n x = 0) ∧
      (∀ x, ∃ m, ∀ n ≥ m, c n x = 0) ∧ ∀ x, (∀ n, c n x = 0) → x = 0 := by
  classical
  have inj : Function.Injective (fun n : ℕ => (2:k)^n) := by
    intro a b h
    have h' : ((2^a : ℕ) : k) = ((2^b : ℕ) : k) := by push_cast; exact h
    exact Nat.pow_right_injective le_rfl (Nat.cast_injective h')
  have ind : iSupIndep (fun n : ℕ => (W ^ n : Submodule k A)) :=
    ((Module.End.eigenspaces_iSupIndep δ.toLinearMap).comp inj).mono fun n x hx =>
      Module.End.mem_eigenspace_iff.mpr (G.power n x hx)
  have H := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ind G.total
  let E := LinearEquiv.ofBijective
    (DirectSum.coeLinearMap (fun n : ℕ => (W ^ n : Submodule k A))) H
  have hE (n : ℕ) (x : A) (hx : x ∈ W ^ n) :
      E.symm x = DirectSum.lof k ℕ (fun n => (W ^ n : Submodule k A)) n ⟨x,hx⟩ := by
    apply E.injective
    rw [E.apply_symm_apply]
    exact (DirectSum.coeLinearMap_lof (R:=k) (fun n : ℕ => (W ^ n : Submodule k A)) n ⟨x,hx⟩).symm
  let c := fun n => (W ^ n).subtype.comp
    ((DirectSum.component k ℕ (fun n => (W ^ n : Submodule k A)) n).comp E.symm.toLinearMap)
  have hc (n : ℕ) (x : A) : c n x = ((E.symm x) n).val := rfl
  refine ⟨c,fun n x => ((E.symm x) n).property,?_,?_,?_,?_⟩
  · intro n x hx
    rw [hc,hE n x hx,DirectSum.lof_apply]
  · intro n m hn x hx
    rw [hc,hE m x hx]
    have h := DirectSum.component.of k (M:=fun n : ℕ => (W ^ n : Submodule k A)) n m ⟨x,hx⟩
    rw [dite_eq_right hn.symm] at h
    exact congrArg Subtype.val h
  · intro x
    refine ⟨(E.symm x).support.sup id + 1,fun n hn => ?_⟩
    rw [hc]
    by_contra h
    have hm : n ∈ (E.symm x).support := DFinsupp.mem_support_iff.mpr
      fun hz => h (congrArg Subtype.val hz)
    have := Finset.le_sup (f:=id) hm
    simp only [id] at this
    omega
  · intro x h
    have : E.symm x = 0 := DFinsupp.ext fun n => Subtype.ext (h n)
    exact E.symm.map_eq_zero_iff.mp this

/-- The part of degree at least N. -/
def upper (W : Submodule k A) (N : ℕ) : Submodule k A := ⨆ n : ℕ, W ^ (N+n)

theorem pow_le_upper {N n : ℕ} (h : N ≤ n) : W ^ n ≤ upper W N := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  exact le_iSup (fun n => W ^ (N+n)) n

theorem upper_mul {N : ℕ} {x y : A} (hx : x ∈ upper W N) (hy : y ∈ upper W N) :
    x*y ∈ upper W N := by
  have h : upper W N * upper W N ≤ upper W N := by
    conv_lhs => rw [upper,Submodule.iSup_mul]
    refine iSup_le fun n => ?_
    rw [Submodule.mul_iSup]
    refine iSup_le fun m => ?_
    rw [← pow_add]
    exact pow_le_upper (by omega)
  exact h (Submodule.mul_mem_mul hx hy)

/-- A linear identity on the tail may be checked on the graded pieces. -/
theorem upper_eq {V : Type*} [AddCommGroup V] [Module k V] {N : ℕ} {u v : A →ₗ[k] V}
    (h : ∀ n ≥ N, ∀ x ∈ W ^ n, u x = v x) {x : A} (hx : x ∈ upper W N) : u x = v x := by
  have H : upper W N ≤ LinearMap.eqLocus u v :=
    iSup_le fun n y hy => h _ (Nat.le_add_right _ _) y hy
  exact H hx

theorem upper_stable (G : Generated ρ δ W) (N : ℕ) : Stable ρ (upper W N) := by
  intro g x hx
  have H : upper W N ≤ (upper W N).comap (ρ g) :=
    iSup_le fun n y hy => pow_le_upper (Nat.le_add_right N n) (G.pow _ g y hy)
  exact H hx

variable {N a : ℕ} {f : Module.End k A} {T : Crossing k J}

theorem Shift.upper_maps (F : Shift ρ W N a f) {x : A} (hx : x ∈ upper W N) :
    f x ∈ upper W N := by
  have H : upper W N ≤ (upper W N).comap f :=
    iSup_le fun n y hy => pow_le_upper (by omega) (F.maps _ (Nat.le_add_right N n) y hy)
  exact H hx

/-- The image of T - id. -/
def differences (W : Submodule k A) (N : ℕ) (f : Module.End k A) : Submodule k (upper W N) :=
  ((upper W N).map (f - 1)).comap (upper W N).subtype

theorem mem_differences {x : upper W N} :
    x ∈ differences W N f ↔ ∃ y ∈ upper W N, f y - y = x.val := Iff.rfl

theorem Shift.diff_right (F : Shift ρ W N a f) {x : upper W N}
    (hx : x ∈ differences W N f) (y : upper W N) :
    (⟨x.val*y.val,upper_mul x.property y.property⟩ : upper W N) ∈ differences W N f := by
  obtain ⟨z,hz,he⟩ := hx
  refine ⟨z*y.val,upper_mul hz y.property,?_⟩
  have h : f (z*y.val) = f z * y.val :=
    upper_eq (u:=f.comp (LinearMap.mulRight k y.val)) (v:=(LinearMap.mulRight k y.val).comp f)
      (fun n hn x hx => F.right n hn x hx _) hz
  change f (z*y.val) - z*y.val = x.val*y.val
  rw [h,← sub_mul]
  exact congrArg (fun z => z*y.val) he

theorem Shift.diff_left (F : Shift ρ W N a f) (G : Generated ρ δ W)
    (hb : Channel.Braided ρ T) {x : upper W N}
    (hx : x ∈ differences W N f) (y : upper W N) :
    (⟨y.val*x.val,upper_mul y.property x.property⟩ : upper W N) ∈ differences W N f := by
  obtain ⟨z,hz,he⟩ := hx
  refine ⟨y.val*z,upper_mul y.property hz,?_⟩
  have h : f (y.val*z) = y.val * f z :=
    upper_eq (u:=f.comp (LinearMap.mulLeft k y.val)) (v:=(LinearMap.mulLeft k y.val).comp f)
      (fun n hn x hx => F.left G hb n hn x hx _) hz
  change f (y.val*z) - y.val*z = y.val*x.val
  rw [h,← mul_sub]
  exact congrArg (fun z => y.val*z) he

/-- Multiplication of the nonunital algebra in degrees at least N. -/
def upperMul (W : Submodule k A) (N : ℕ) : upper W N →ₗ[k] upper W N →ₗ[k] upper W N :=
  LinearMap.mk₂ k (fun x y => ⟨x.val*y.val,upper_mul x.property y.property⟩)
    (fun _ _ _ => Subtype.ext (add_mul _ _ _))
    (fun _ _ _ => Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (mul_add _ _ _))
    (fun _ _ _ => Subtype.ext (mul_smul_comm _ _ _))

abbrev Wrapped (W : Submodule k A) (N : ℕ) (f : Module.End k A) := upper W N ⧸ differences W N f

/-- The product on the quotient by the image of T - id. -/
def Shift.wrappedMul (F : Shift ρ W N a f) (G : Generated ρ δ W) (hb : Channel.Braided ρ T) :
    Wrapped W N f →ₗ[k] Wrapped W N f →ₗ[k] Wrapped W N f :=
  (differences W N f).liftQ
    { toFun := fun x => (differences W N f).mapQ (differences W N f) (upperMul W N x)
        (fun y hy => F.diff_left G hb hy x)
      map_add' := by
        intro x y
        refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
        exact congrArg (differences W N f).mkQ (LinearMap.map_add₂ (upperMul W N) x y z)
      map_smul' := by
        intro c x
        refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
        exact congrArg (differences W N f).mkQ (LinearMap.map_smul₂ (upperMul W N) c x z) }
    (by
      intro x hx
      refine LinearMap.mem_ker.mpr (Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_))
      exact (Submodule.Quotient.mk_eq_zero _).mpr (F.diff_right hx z))

/-- The quotient algebra. -/
@[instance_reducible] def Shift.wrapped (F : Shift ρ W N a f) (G : Generated ρ δ W) (hb : Channel.Braided ρ T) :
    NonUnitalRing (Wrapped W N f) where
  __ := (inferInstance : AddCommGroup (Wrapped W N f))
  mul x y := F.wrappedMul G hb x y
  mul_assoc x y z := by
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨y,rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨z,rfl⟩ := Submodule.mkQ_surjective _ z
    exact congrArg (differences W N f).mkQ (Subtype.ext (mul_assoc _ _ _))
  left_distrib x y z := (F.wrappedMul G hb x).map_add y z
  right_distrib x y z := (F.wrappedMul G hb).map_add₂ x y z
  zero_mul x := (F.wrappedMul G hb).map_zero₂ x
  mul_zero x := (F.wrappedMul G hb x).map_zero

/-- Each vector is identified with its image under T. -/
theorem Shift.identify (F : Shift ρ W N a f) (x : upper W N) :
    (differences W N f).mkQ ⟨f x.val,F.upper_maps x.property⟩ = (differences W N f).mkQ x := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x.val,x.property,rfl⟩

/-- A homogeneous vector has representatives in arbitrarily high degree. -/
theorem Shift.high_representative (F : Shift ρ W N a f) {n : ℕ} (hn : N ≤ n) {x : A}
    (hx : x ∈ W ^ n) (m : ℕ) : ∃ (y : A) (hy : y ∈ W ^ (n+m*a)),
      (differences W N f).mkQ ⟨y,pow_le_upper (by omega) hy⟩ =
        (differences W N f).mkQ ⟨x,pow_le_upper hn hx⟩ := by
  induction m with
  | zero => exact ⟨x,by simpa using hx,rfl⟩
  | succ m ih =>
    obtain ⟨y,hy,he⟩ := ih
    refine ⟨f y,?_,(F.identify ⟨y,_⟩).trans he⟩
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact F.maps _ (by omega) y hy

theorem wrapped_induction {P : Submodule k (Wrapped W N f)}
    (h : ∀ n (hn : N ≤ n) x (hx : x ∈ W ^ n),
      (differences W N f).mkQ ⟨x,pow_le_upper hn hx⟩ ∈ P) : P = ⊤ := by
  apply top_unique
  rintro y -
  obtain ⟨⟨y,hy⟩,rfl⟩ := Submodule.mkQ_surjective _ y
  let U := (P.comap (differences W N f).mkQ).map (upper W N).subtype
  have H : upper W N ≤ U := iSup_le fun n x hx => ⟨⟨x,_⟩,h _ (Nat.le_add_right N n) x hx,rfl⟩
  obtain ⟨z,hz,he⟩ := H hy
  have : z = ⟨y,hy⟩ := Subtype.ext he
  exact this ▸ hz

/-- The quotient is spanned by the degrees from N to N+a-1. -/
theorem Shift.wrapped_finite (F : Shift ρ W N a f) (G : Generated ρ δ W) (ha : 0 < a) :
    Module.Finite k (Wrapped W N f) := by
  let V : Submodule k A := ⨆ i : Fin a, W ^ (N+i)
  have hV : V.FG := Submodule.fg_iSup _ fun i => G.fg.pow _
  have hle : V ≤ upper W N := iSup_le fun i => pow_le_upper (Nat.le_add_right _ _)
  haveI : Module.Finite k V := Module.Finite.iff_fg.mpr hV
  let u := (differences W N f).mkQ.comp (Submodule.inclusion hle)
  have hu : LinearMap.range u = ⊤ := by
    apply wrapped_induction
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn x hx
      by_cases hlt : n < N+a
      · have hxV : x ∈ V := by
          have h : W ^ n ≤ V := by
            have := le_iSup (fun i : Fin a => W ^ (N+i)) ⟨n-N,by omega⟩
            simpa only [Nat.add_sub_cancel' hn] using this
          exact h hx
        exact ⟨⟨x,hxV⟩,rfl⟩
      · have he : n = (n-a)+a := by omega
        obtain ⟨y,hy,rfl⟩ := F.onto (n-a) (by omega) x (he ▸ hx)
        have h := F.identify ⟨y,pow_le_upper (by omega) hy⟩
        exact h ▸ ih (n-a) (by omega) (by omega) y hy
  exact Module.Finite.of_surjective u (LinearMap.range_eq_top.mp hu)

/-- The quotient is nonzero: a vector of degree N in the image of T - id is
zero, as one sees in the highest degree. -/
theorem Shift.wrapped_nontrivial [CharZero k] (F : Shift ρ W N a f) (G : Generated ρ δ W)
    (ha : 0 < a) (hn : NoTail W ⊥) : Nontrivial (Wrapped W N f) := by
  obtain ⟨c,hc,hc',hc0,hfin,-⟩ := components G
  apply Submodule.Quotient.nontrivial_iff.mpr
  intro htop
  apply hn N
  intro x hx
  change x = 0
  obtain ⟨y,hy,he⟩ := mem_differences.mp
    (show (⟨x,pow_le_upper le_rfl hx⟩ : upper W N) ∈ differences W N f by rw [htop]; trivial)
  change f y - y = x at he
  have shift (n : ℕ) (hn : N ≤ n) : c (n+a) (f y) = f (c n y) := by
    refine upper_eq (u:=(c (n+a)).comp f) (v:=f.comp (c n)) (fun m hm z hz => ?_) hy
    change c _ (f z) = f (c _ z)
    by_cases h : n = m
    · subst m
      rw [hc' _ z hz,hc' _ _ (F.maps n hn z hz)]
    · rw [hc0 n m h z hz,map_zero,hc0 _ _ (by omega) _ (F.maps m hm z hz)]
  have next (n : ℕ) (hn : N ≤ n) : f (c n y) = c (n+a) y := by
    have h := congrArg (c (n+a)) he
    rw [map_sub,shift n hn,hc0 _ N (by omega) x hx] at h
    exact sub_eq_zero.mp h
  have zero (m : ℕ) : ∀ n, N ≤ n → c (n+m*a) y = 0 → c n y = 0 := by
    induction m with
    | zero => intro n _ h; simpa using h
    | succ m ih =>
      intro n hn h
      apply ih n hn
      apply F.kernel _ (show N ≤ n+m*a by omega) _ (hc _ _)
      rw [next _ (by omega)]
      rwa [Nat.succ_mul,← Nat.add_assoc] at h
  have hy0 : c N y = 0 := by
    obtain ⟨m,hm⟩ := hfin y
    exact zero m N le_rfl (hm _ (by nlinarith))
  have hf0 : c N (f y) = 0 := by
    refine upper_eq (u:=(c N).comp f) (v:=0) (fun m hm z hz => ?_) hy
    exact hc0 _ _ (by omega) _ (F.maps m hm z hz)
  rw [← hc' N x hx,← he,map_sub,hf0,hy0,sub_zero]

/-- The multiplication of the quotient is surjective. -/
theorem Shift.wrapped_onto (F : Shift ρ W N a f) (G : Generated ρ δ W)
    (hb : Channel.Braided ρ T) (ha : 0 < a) :
    LinearMap.range (TensorProduct.lift (F.wrappedMul G hb)) = ⊤ := by
  apply wrapped_induction
  intro n hn x hx
  obtain ⟨y,hy,he⟩ := F.high_representative hn hx N
  rw [← he]
  have hle : N ≤ n+N*a-N := by
    have := Nat.le_mul_of_pos_right N ha
    omega
  have hdeg : W ^ (n+N*a) = W ^ N * W ^ (n+N*a-N) := by
    rw [← pow_add]
    congr 1
    omega
  have H : W ^ N * W ^ (n+N*a-N) ≤
      ((LinearMap.range (TensorProduct.lift (F.wrappedMul G hb))).comap
        (differences W N f).mkQ).map (upper W N).subtype := by
    rw [Submodule.mul_le]
    intro u hu v hv
    exact ⟨⟨u*v,upper_mul (pow_le_upper le_rfl hu) (pow_le_upper hle hv)⟩,
      ⟨(differences W N f).mkQ ⟨u,pow_le_upper le_rfl hu⟩ ⊗ₜ[k]
        (differences W N f).mkQ ⟨v,pow_le_upper hle hv⟩,rfl⟩,rfl⟩
  obtain ⟨z,hz,hz'⟩ := H (hdeg ▸ hy)
  have h : z = ⟨y,pow_le_upper (by omega) hy⟩ := Subtype.ext hz'
  exact h ▸ hz

/-- The action on the quotient. -/
theorem Shift.wrapped_action (F : Shift ρ W N a f) (G : Generated ρ δ W) :
    ∃ σ : J →ₐ[k] Module.End k (Wrapped W N f), ∀ g (x : upper W N),
      σ g ((differences W N f).mkQ x) =
        (differences W N f).mkQ ⟨ρ g x.val,upper_stable G N g _ x.property⟩ := by
  have stable (g : J) : differences W N f ≤ (differences W N f).comap
      ((ρ g).restrict (upper_stable G N g)) := by
    rintro x ⟨y,hy,he⟩
    refine ⟨ρ g y,upper_stable G N g y hy,?_⟩
    have h : f (ρ g y) = ρ g (f y) :=
      upper_eq (u:=f.comp (ρ g)) (v:=(ρ g).comp f) (fun n hn x hx => F.act n hn x hx g) hy
    change f (ρ g y) - ρ g y = ρ g x.val
    rw [h,← map_sub]
    exact congrArg (ρ g) he
  let s : J →ₗ[k] Module.End k (Wrapped W N f) :=
    { toFun := fun g => (differences W N f).mapQ _ _ (stable g)
      map_add' := by
        intro g h
        refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
        refine congrArg (differences W N f).mkQ (Subtype.ext ?_)
        change ρ (g+h) x.val = ρ g x.val + ρ h x.val
        rw [map_add]; rfl
      map_smul' := by
        intro c g
        refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
        refine congrArg (differences W N f).mkQ (Subtype.ext ?_)
        change ρ (c • g) x.val = c • ρ g x.val
        rw [map_smul]; rfl }
  refine ⟨AlgHom.ofLinearMap s ?_ ?_,fun _ _ => rfl⟩
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    refine congrArg (differences W N f).mkQ (Subtype.ext ?_)
    change ρ 1 x.val = x.val
    rw [map_one]; rfl
  · intro g h
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    refine congrArg (differences W N f).mkQ (Subtype.ext ?_)
    change ρ (g*h) x.val = ρ g (ρ h x.val)
    rw [map_mul]; rfl

end Tails
end LeanK6.ColoredSpheres.Braid
