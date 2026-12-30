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

public import LeanK6.Rigidity.Cohomology.Extension.LocalCochains
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Data.Complex.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Topology.LocallyConstant.Basic
public import LeanK6.Rigidity.Cohomology.Geometry.SNCWindow

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Averaging the Alexander–Spanier complex for a finite deck group.
For a right action on the space, transport on the coefficients is a
left action. The compensating conventions make the pullback action
on cochains a left action. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.LocalCochains
open Set Finset
open scoped BigOperators
set_option maxHeartbeats 950000
set_option maxRecDepth 4250
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

structure Rotation (Γ X : Type*) [Group Γ] [TopologicalSpace X] where
  move : Γ → X ≃ₜ X
  one (x : X) : move 1 x = x
  mul (g h : Γ) (x : X) : move (g*h) x = move h (move g x)

variable {Γ X V : Type*} [Group Γ] [TopologicalSpace X]
  [AddCommGroup V] [Module ℂ V]
  (e : Rotation Γ X) (ρ : Γ →* (V ≃ₗ[ℂ] V))

def twist {n : ℕ} (g : Γ) : Terms X V n →ₗ[ℂ] Terms X V n where
  toFun f z := ρ g (f (e.move g ∘ z))
  map_add' f h := funext fun z => map_add (ρ g) _ _
  map_smul' c f := funext fun z => (ρ g).map_smul c _

@[simp] theorem twist_value {n : ℕ} (g : Γ) (f : Terms X V n) (z : Fin n → X) :
    twist e ρ g f z = ρ g (f (e.move g ∘ z)) := rfl

theorem twist_mul {n : ℕ} (g h : Γ) (f : Terms X V n) :
    twist e ρ g (twist e ρ h f) = twist e ρ (g*h) f := by
  funext z
  simp only [twist_value,map_mul,LinearEquiv.mul_apply]
  congr 3
  funext i
  exact (e.mul g h (z i)).symm

private theorem head_post (L : V →ₗ[ℂ] V) {n : ℕ} (f : Terms X V (n+1)) (x : X) :
    headPut x (L ∘ f) = L ∘ headPut x f := rfl

private theorem post_delta (L : V →ₗ[ℂ] V) {n : ℕ} (f : Terms X V n) :
    delta (L ∘ f) = L ∘ delta f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply every_head
    intro x
    simp only [head_step,head_post,ih]
    exact funext fun z => (L.map_sub _ _).symm

theorem twist_delta {n : ℕ} (g : Γ) (f : Terms X V n) :
    twist e ρ g (delta f) = delta (twist e ρ g f) := by
  change (ρ g).toLinearMap ∘ pull (e.move g) (delta f) =
    delta ((ρ g).toLinearMap ∘ pull (e.move g) f)
  rw [pull_delta,post_delta]

def Stable (s : Set X) : Prop := ∀ g, Set.MapsTo (e.move g) s s

def Fixed {n : ℕ} (f : Terms X V n) : Prop := ∀ g, twist e ρ g f = f

def GermFixed (s : Set X) {n : ℕ} (f : Terms X V n) : Prop :=
  ∀ g, Equivalent s (twist e ρ g f) f

theorem equivalent_twist {n : ℕ} {s : Set X} (stable : Stable e s)
    {f h : Terms X V n} (q : Equivalent s f h) (g : Γ) :
    Equivalent s (twist e ρ g f) (twist e ρ g h) := by
  intro x hx
  obtain ⟨W,o,w,t⟩ := q (e.move g x) (stable g hx)
  refine ⟨(e.move g) ⁻¹' W,o.preimage (e.move g).continuous,w,?_⟩
  intro z hz
  exact congrArg (ρ g) (t _ hz)

theorem equivalent_smul {n : ℕ} {s : Set X}
    {f h : Terms X V n} (q : Equivalent s f h) (a : ℂ) :
    Equivalent s (a • f) (a • h) := by
  intro x hx
  obtain ⟨W,o,w,t⟩ := q x hx
  exact ⟨W,o,w,fun z j => congrArg (a • ·) (t _ j)⟩

theorem delta_smul {n : ℕ} (a : ℂ) (f : Terms X V n) :
    delta (a • f) = a • delta f := by
  have hp := post_delta (a • (LinearMap.id : V →ₗ[ℂ] V)) f
  have ht {l : ℕ} (s : Terms X V l) : (↑(a • (LinearMap.id : V →ₗ[ℂ] V)) : V → V) ∘ s = a • s := by
    funext z
    simp
  simpa only [ht] using! hp

variable [Fintype Γ]

def reynolds {n : ℕ} (f : Terms X V n) : Terms X V n :=
  (Fintype.card Γ : ℂ)⁻¹ • ∑ g, twist e ρ g f

theorem reynolds_fixed {n : ℕ} (f : Terms X V n) : Fixed e ρ (reynolds e ρ f) := by
  classical
  intro g
  unfold reynolds
  rw [map_smul,map_sum]
  congr 1
  simp_rw [twist_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)

theorem reynolds_delta {n : ℕ} (f : Terms X V n) :
    reynolds e ρ (delta f) = delta (reynolds e ρ f) := by
  unfold reynolds
  rw [delta_smul,delta_sum]
  simp_rw [twist_delta]

theorem reynolds_zero {n : ℕ} : reynolds e ρ (0 : Terms X V n) = 0 := by
  unfold reynolds
  simp

theorem reynolds_equivalent {n : ℕ} {s : Set X} (stable : Stable e s)
    {f h : Terms X V n} (q : Equivalent s f h) :
    Equivalent s (reynolds e ρ f) (reynolds e ρ h) :=
  equivalent_smul (Equivalent.sum univ _ _ (fun g _ => equivalent_twist e ρ stable q g)) _

theorem reynolds_rep {n : ℕ} {s : Set X} {f : Terms X V n} (q : GermFixed e ρ s f) :
    Equivalent s (reynolds e ρ f) f := by
  classical
  have he := equivalent_smul
    (Equivalent.sum (s:=s) univ (fun g : Γ => twist e ρ g f) (fun _ => f) (fun g _ => q g))
    (Fintype.card Γ : ℂ)⁻¹
  have nz : (Fintype.card Γ : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simpa [reynolds,Finset.sum_const,nsmul_eq_mul',←Nat.cast_smul_eq_nsmul ℂ,
    smul_smul,nz] using he

theorem strict_cocycle {n : ℕ} {s : Set X} (stable : Stable e s)
    {f : Terms X V (n+1)} (inv : GermFixed e ρ s f) (closed : Equivalent s (delta f) 0) :
    ∃ u : Terms X V (n+1), Fixed e ρ u ∧ Equivalent s u f ∧ Equivalent s (delta u) 0 := by
  refine ⟨reynolds e ρ f,reynolds_fixed e ρ f,reynolds_rep e ρ inv,?_⟩
  rw [←reynolds_delta]
  simpa only [reynolds_zero] using! reynolds_equivalent e ρ stable closed

theorem strict_primitive {n : ℕ} {s : Set X} (stable : Stable e s) (hs : Sound V s n)
    {f : Terms X V (n+1)} (inv : GermFixed e ρ s f) (closed : Equivalent s (delta f) 0) :
    ∃ g : Terms X V n, Fixed e ρ g ∧ Equivalent s (delta g) f := by
  obtain ⟨g,hg⟩ := hs f closed
  refine ⟨reynolds e ρ g,reynolds_fixed e ρ g,?_⟩
  rw [←reynolds_delta]
  exact (reynolds_equivalent e ρ stable hg).chain (reynolds_rep e ρ inv)

end LeanK6.PeriodMaps.Sphere.Geo.LocalCochains
end


/-! Arity one in the deck-equivariant Alexander–Spanier complex. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.LocalCochains
open Set Filter
open scoped Topology
set_option maxHeartbeats 680000
set_option linter.unusedSectionVars false
variable {Γ X V : Type*} [Group Γ] [TopologicalSpace X]
  [AddCommGroup V] [Module ℂ V]

def oneRead (f : Terms X V 1) : X → V := fun x => f (fun _ => x)
def oneWrite (v : X → V) : Terms X V 1 := fun z => v (z 0)

@[simp] theorem oneRead_oneWrite (v : X → V) : oneRead (oneWrite v) = v := rfl
@[simp] theorem oneWrite_oneRead (f : Terms X V 1) : oneWrite (oneRead f) = f := by
  funext z
  have e : (fun _ : Fin 1 => z 0) = z := funext fun i => congrArg z (Subsingleton.elim 0 i)
  exact congrArg f e

theorem delta_pair (f : Terms X V 1) (z : Fin 2 → X) :
    delta f z = oneRead f (z 1) - oneRead f (z 0) := by
  change f (Fin.tail z) - f (Fin.cons (z 0) (Fin.tail (Fin.tail z))) = _
  have h1 : Fin.tail z = (fun _ : Fin 1 => z 1) := by
    funext i
    rw [show i = 0 from Subsingleton.elim i 0]
    rfl
  have h0 : Fin.cons (z 0) (Fin.tail (Fin.tail z)) = (fun _ : Fin 1 => z 0) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact Fin.elim0 i
  rw [h0,h1]
  rfl

theorem zero_local (f : Terms X V 1) :
    Equivalent (Set.univ : Set X) (delta f) 0 ↔ IsLocallyConstant (oneRead f) := by
  refine ⟨fun h => (IsLocallyConstant.iff_eventually_eq _).mpr ?_,fun h x hx => ?_⟩
  · intro x
    obtain ⟨W,o,w,t⟩ := h x (mem_univ x)
    filter_upwards [o.mem_nhds w] with y hy
    let z : Fin 2 → X := Fin.cons x (fun _ => y)
    have hW (i : Fin 2) : z i ∈ W := by
      cases i using Fin.cases
      · exact w
      · exact hy
    have h := t z hW
    rw [delta_pair] at h
    exact sub_eq_zero.mp h
  · let W := {z | oneRead f z = oneRead f x}
    refine ⟨W,h.isOpen_fiber _,rfl,?_⟩
    intro z hz
    rw [delta_pair,show oneRead f (z 1) = oneRead f x from hz 1,
      show oneRead f (z 0) = oneRead f x from hz 0,sub_self,Pi.zero_apply]

theorem equivalent_one_eq {f h : Terms X V 1} (q : Equivalent (Set.univ : Set X) f h) :
    f = h := by
  funext z
  obtain ⟨W,_,w,u⟩ := q (z 0) (mem_univ _)
  exact u z (fun i => (show i=0 from Subsingleton.elim i 0).symm ▸ w)

variable (e : Rotation Γ X) (ρ : Γ →* (V ≃ₗ[ℂ] V))

theorem zero_fixed (f : Terms X V 1) :
    Fixed e ρ f ↔ ∀ g x, oneRead f (e.move g x) = (ρ g).symm (oneRead f x) := by
  constructor
  · intro h g x
    have a := congrFun (h g) (fun _ => x)
    change ρ g (oneRead f (e.move g x)) = oneRead f x at a
    exact (ρ g).injective (by rw [a,LinearEquiv.apply_symm_apply])
  · intro h g
    funext z
    have u : (fun _ : Fin 1 => z 0) = z := funext fun i => congrArg z (Subsingleton.elim 0 i)
    have a := congrArg (ρ g) (h g (z 0))
    change ρ g (f (e.move g ∘ (fun _ : Fin 1 => z 0))) =
      ρ g ((ρ g).symm (f (fun _ : Fin 1 => z 0))) at a
    rw [u,LinearEquiv.apply_symm_apply] at a
    exact a

theorem germ_fixed_one (f : Terms X V 1) :
    GermFixed e ρ (univ : Set X) f ↔ Fixed e ρ f :=
  ⟨fun h g => equivalent_one_eq (h g),fun h g => by rw [h g]; exact Equivalent.steady _ _⟩

def Parallel :=
  {f : LocallyConstant X V // ∀ g x, f (e.move g x) = (ρ g).symm (f x)}

def ZeroCocycle :=
  {f : Terms X V 1 // Fixed e ρ f ∧ Equivalent (univ : Set X) (delta f) 0}

def zeroCocycleEquiv : Parallel e ρ ≃ ZeroCocycle e ρ where
  toFun f := ⟨oneWrite f.val,
    (zero_fixed e ρ _).mpr (by simpa only [oneRead_oneWrite] using! f.property),
    (zero_local _).mpr (by simpa only [oneRead_oneWrite] using! f.val.isLocallyConstant)⟩
  invFun f := ⟨⟨oneRead f.val,(zero_local _).mp f.property.2⟩,
    (zero_fixed e ρ _).mp f.property.1⟩
  left_inv f := Subtype.ext (LocallyConstant.ext fun _ => rfl)
  right_inv f := Subtype.ext (oneWrite_oneRead f.val)

end LeanK6.PeriodMaps.Sphere.Geo.LocalCochains
end


/-! The equivariant degree-zero Alexander–Spanier sections are exactly
the sections of the extended local system on a Kummer window. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open LeanK6.PeriodMaps.Atlas
open Set
set_option maxHeartbeats 800000

variable (J : Type) (r : ℕ) [NeZero r] (O : Set (Poly J false))

def windowRotation : LocalCochains.Rotation (Labels J r) (Window J r O) where
  move := rotateWindow J r O
  one x := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    change 1 * (x.val i).val = _
    exact one_mul _
  mul g h x := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    change (g i).val.val * (h i).val.val * (x.val i).val =
      (h i).val.val * ((g i).val.val * (x.val i).val)
    rw [mul_left_comm,mul_assoc]

variable {V I : Type*} [AddCommGroup V] [Module ℂ V]
variable (D : Atlas.Charts (Poly J true) (V ≃ₗ[ℂ] V) I)
  (o : Poly J true) (T : Gauge D (polyPower J r) o)

abbrev windowRep : Labels J r →* (V ≃ₗ[ℂ] V) := by
  letI := poly_path J
  exact Gauge.deckRep D (polyPower J r) o T (deck r J)

/-- The deck action on functions agrees with the gauge action on the coefficients. -/
theorem window_cochain_fixed (f : LocalCochains.Terms (Window J r O) V 1) :
    LocalCochains.Fixed (windowRotation J r O) (windowRep J r D o T) f ↔
    ∀ g x, LocalCochains.oneRead f (rotateWindow J r O g x) =
      labelAction J r D o T g (LocalCochains.oneRead f x) :=
  LocalCochains.zero_fixed _ _ f

variable [Fintype J]

def windowCochains (op : IsOpen O) :
    FlatSection D (CutBase J O) ≃
      LocalCochains.ZeroCocycle (windowRotation J r O) (windowRep J r D o T) :=
  (windowSections J r D o T O op).trans
    (LocalCochains.zeroCocycleEquiv (windowRotation J r O) (windowRep J r D o T))

end LeanK6.PeriodMaps.Sphere.Geo.SNC
end
