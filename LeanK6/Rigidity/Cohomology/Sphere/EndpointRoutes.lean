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

public import LeanK6.Rigidity.Cohomology.Geometry.GeoSubgroup
public import Mathlib.Algebra.Group.TransferInstance

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Endpoint
open Set Topology
open Atlas.PathClasses
open scoped unitInterval Classical
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
attribute [local instance] Path.Homotopic.setoid

structure Action (P X : Type*) [Group P] [TopologicalSpace X] where
  move : P → X ≃ₜ X
  mul : ∀ g h x, move (g*h) x = move h (move g x)
  one : ∀ x, move 1 x = x

variable {P X : Type*} [Group P] [TopologicalSpace X] (A : Action P X)

def Action.setoid : Setoid X where
  r x y := ∃ g, A.move g x = y
  iseqv := {
    refl := fun x => ⟨1,A.one x⟩
    symm := by
      rintro x y ⟨g,rfl⟩
      exact ⟨g⁻¹,by rw [← A.mul,mul_inv_cancel,A.one]⟩
    trans := by
      rintro x y z ⟨g,rfl⟩ ⟨h,rfl⟩
      exact ⟨g*h,A.mul _ _ _⟩ }

abbrev Action.Space := Quotient A.setoid
def Action.project : X → A.Space := Quotient.mk _

theorem Action.orbit (x y : X) :
    A.project x = A.project y ↔ ∃ g : P, A.move g x = y :=
  ⟨fun e => Quotient.exact (s:=A.setoid) e,fun e => Quotient.sound (s:=A.setoid) e⟩

def Action.deck (free : ∀ g x, A.move g x = x → g = 1) : Deck A.project P where
  onto := isQuotientMap_quotient_mk'.surjective
  cont := isQuotientMap_quotient_mk'.continuous
  op := by
    intro U hU
    have qm : IsQuotientMap A.project := isQuotientMap_quotient_mk'
    rw [←qm.isOpen_preimage]
    have e : A.project ⁻¹' (A.project '' U) = ⋃ g, A.move g '' U := by
      ext x
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨y,hy,h⟩
        obtain ⟨g,hg⟩ := (A.orbit y x).mp h
        exact ⟨g,y,hy,hg⟩
      · rintro ⟨g,y,hy,hg⟩
        exact ⟨y,hy,(A.orbit y x).mpr ⟨g,hg⟩⟩
    rw [e]
    exact isOpen_iUnion fun g => (A.move g).isOpenMap U hU
  move := A.move
  mul := A.mul
  one := A.one
  free := free
  orbit := A.orbit

variable {Y : Type*} [TopologicalSpace Y]
def Action.prod (B : Action P Y) : Action P (X × Y) where
  move g := (A.move g).prodCongr (B.move g)
  mul g h x := Prod.ext (A.mul g h x.1) (B.mul g h x.2)
  one x := Prod.ext (A.one x.1) (B.one x.2)

abbrev Action.Routes (x : X) := Σ g : P, Path.Homotopic.Quotient x (A.move g x)

section Concrete
variable (P X : Type*) [Group P] [TopologicalSpace X]

/-- Convert a continuous left action to the endpoint convention. -/
def Action.ofMulAction [MulAction P X] [ContinuousConstSMul P X] : Action P X where
  move g := {
    toFun := fun x => g⁻¹ • x
    invFun := fun x => g • x
    left_inv x := by simp [smul_smul]
    right_inv x := by simp [smul_smul]
    continuous_toFun := continuous_const_smul _
    continuous_invFun := continuous_const_smul _ }
  mul g h x := by change (g*h)⁻¹ • x = h⁻¹ • (g⁻¹ • x); rw [mul_inv_rev,smul_smul]
  one x := by change (1:P)⁻¹ • x = x; simp

variable [Group X] [IsTopologicalGroup X]

/-- Inverse left multiplication by the image of the label. -/
def Action.leftRegular (f : P →* X) : Action P X where
  move g := {
    toFun := fun x => f g⁻¹ * x
    invFun := fun x => f g * x
    left_inv x := by simp [← mul_assoc]
    right_inv x := by simp [← mul_assoc]
    continuous_toFun := continuous_const.mul continuous_id
    continuous_invFun := continuous_const.mul continuous_id }
  mul g h x := by
    change f ((g*h)⁻¹) * x = f h⁻¹ * (f g⁻¹ * x)
    rw [mul_inv_rev,map_mul,mul_assoc]
  one x := by change f ((1:P)⁻¹) * x = x; simp

theorem Action.leftRegular_free (f : P →* X) (h : Function.Injective f) :
    ∀ g x, (Action.leftRegular P X f).move g x = x → g = 1 := by
  intro g x e
  have t : f g⁻¹ * x = 1 * x := e.trans (one_mul x).symm
  have eg : f g⁻¹ = f 1 := by simpa only [map_one] using! mul_right_cancel t
  exact inv_eq_one.mp (h eg)
end Concrete

section Cast
variable {Z : Type*} [TopologicalSpace Z] {x y y' : Z}

def castTo (e : y' = y) : Path.Homotopic.Quotient x y ≃ Path.Homotopic.Quotient x y' := by
  cases e
  exact Equiv.refl _

theorem castTo_mk (e : y' = y) (a : Path x y) :
    castTo e (Quotient.mk _ a) = Quotient.mk _ (a.cast rfl e) := by
  cases e
  rfl
end Cast

section Cover
variable {G F : Type*} [Group G] [TopologicalSpace F] {q : X → F} (D : Deck q G)
  [Finite G] [T2Space X] (x : X)

abbrev Routes := Σ g : G, Path.Homotopic.Quotient x (D.move g x)

def close (a : Routes D x) : FundamentalGroup F (q x) :=
  pack (castTo (D.move_eq a.1 x).symm (a.2.map ⟨q,D.cont⟩))

theorem close_mk (g : G) (u : Path x (D.move g x)) :
    close D x ⟨g,Quotient.mk _ u⟩ =
      loop ((u.map D.cont).cast rfl (D.move_eq g x).symm) := by
  rw [close]
  change pack (castTo _ (Quotient.mk _ (u.map D.cont))) = _
  rw [castTo_mk]
  rfl

theorem close_track (a : Routes D x) : D.track x (close D x a) = a.1 := by
  rcases a with ⟨g,u⟩
  induction u using Quotient.inductionOn
  rw [close_mk]
  exact D.project_path x g _

theorem close_bijective : Function.Bijective (close D x) := by
  constructor
  · rintro ⟨g,a⟩ ⟨h,b⟩ eq
    have e : g = h := (close_track D x ⟨g,a⟩).symm.trans
      ((congrArg (D.track x) eq).trans (close_track D x ⟨h,b⟩))
    subst h
    congr 1
    apply (D.covering.injective_path_homotopic_map x (D.move g x))
    apply (castTo (D.move_eq g x).symm).injective
    exact congrArg unpack eq
  · intro a
    obtain ⟨v,rfl⟩ := onto a
    obtain ⟨g,u,hu⟩ := D.exists_ends x v
    refine ⟨⟨g,Quotient.mk _ u⟩,?_⟩
    rw [close_mk]
    exact congrArg loop (Path.ext (funext hu))

def closeEquiv : Routes D x ≃ FundamentalGroup F (q x) :=
  Equiv.ofBijective _ (close_bijective D x)

end Cover

section Multiplication
variable {G F : Type*} [Group G] [TopologicalSpace F] {q : X → F} (D : Deck q G)
  [Finite G] [T2Space X] (x : X)

def Route.mul (a b : Routes D x) : Routes D x :=
  ⟨a.1 * b.1,castTo (D.mul _ _ _) (b.2.trans (a.2.map ⟨D.move b.1,(D.move b.1).continuous⟩))⟩

theorem Route.mul_mk (g h : G) (a : Path x (D.move g x)) (b : Path x (D.move h x)) :
    Route.mul D x ⟨g,Quotient.mk _ a⟩ ⟨h,Quotient.mk _ b⟩ =
      ⟨g*h,Quotient.mk _ ((b.trans (a.map (D.move h).continuous)).cast rfl (D.mul g h x))⟩ := by
  change (⟨g*h,castTo (D.mul g h x) (Quotient.mk _ (b.trans (a.map (D.move h).continuous)))⟩ :
    Routes D x) = _
  rw [castTo_mk]

theorem close_mul (a b : Routes D x) :
    close D x (Route.mul D x a b) = close D x a * close D x b := by
  rcases a with ⟨g,a⟩
  rcases b with ⟨h,b⟩
  induction a,b using Quotient.inductionOn₂
  rw [Route.mul_mk,close_mk,close_mk,close_mk,←Atlas.PathClasses.trans]
  apply congrArg loop
  apply Path.ext
  funext u
  simp only [Path.cast_coe,Path.map_coe, Function.comp_apply,Path.trans_apply]
  split
  · rfl
  · exact D.move_eq _ _

end Multiplication

namespace Action
def routeMul (x : X) (a b : A.Routes x) : A.Routes x :=
  ⟨a.1 * b.1,castTo (A.mul _ _ _) (b.2.trans (a.2.map ⟨A.move b.1,(A.move b.1).continuous⟩))⟩

theorem routeMul_mk (x : X) (g h : P) (a : Path x (A.move g x)) (b : Path x (A.move h x)) :
    A.routeMul x ⟨g,Quotient.mk _ a⟩ ⟨h,Quotient.mk _ b⟩ =
      ⟨g*h,Quotient.mk _ ((b.trans (a.map (A.move h).continuous)).cast rfl (A.mul g h x))⟩ := by
  change (⟨g*h,castTo (A.mul g h x) (Quotient.mk _ (b.trans (a.map (A.move h).continuous)))⟩ :
    A.Routes x) = _
  rw [castTo_mk]

instance routesHasMul (x : X) : Mul (A.Routes x) := ⟨A.routeMul x⟩
end Action

section Product
variable (B : Action P Y) (x : X) (y : Y) [SimplyConnectedSpace Y]

def leftRoute : (A.prod B).Routes (x,y) → A.Routes x :=
  fun a => ⟨a.1,Path.Homotopic.projLeft a.2⟩

theorem leftRoute_bijective : Function.Bijective (leftRoute A B x y) := by
  constructor
  · rintro ⟨g,a⟩ ⟨h,b⟩ e
    have gh : g=h := congrArg Sigma.fst e
    subst h
    have e₀ : Path.Homotopic.projLeft a = Path.Homotopic.projLeft b := by
      exact eq_of_heq (Sigma.mk.inj e).2
    have e₁ : Path.Homotopic.projRight a = Path.Homotopic.projRight b := by
      apply Subsingleton.elim
    have e₂ : a=b := by
      rw [←Path.Homotopic.prod_projLeft_projRight a, e₀,e₁,
        Path.Homotopic.prod_projLeft_projRight]
    exact congrArg (Sigma.mk g) e₂
  · rintro ⟨g,a⟩
    obtain ⟨b⟩ := PathConnectedSpace.joined y (B.move g y)
    refine ⟨⟨g,Path.Homotopic.prod a (Quotient.mk _ b)⟩,?_⟩
    change (Sigma.mk g (Path.Homotopic.projLeft (Path.Homotopic.prod a (Quotient.mk _ b))) : A.Routes x) = _
    rw [Path.Homotopic.projLeft_prod]

def leftEquiv : (A.prod B).Routes (x,y) ≃ A.Routes x :=
  Equiv.ofBijective _ (leftRoute_bijective A B x y)

variable [Finite P] [T2Space X] [T2Space Y]
variable (free : ∀ g y, B.move g y = y → g = 1)

def orbitEquiv :
    FundamentalGroup (A.prod B).Space ((A.prod B).project (x,y)) ≃ A.Routes x :=
  ((closeEquiv ((A.prod B).deck (fun g a e => free g a.2 (congrArg Prod.snd e))) (x,y)).symm).trans
    (leftEquiv A B x y)

theorem leftRoute_mul (a b : (A.prod B).Routes (x,y)) :
    leftRoute A B x y ((A.prod B).routeMul (x,y) a b) =
      A.routeMul x (leftRoute A B x y a) (leftRoute A B x y b) := by
  rcases a with ⟨g,a⟩
  rcases b with ⟨h,b⟩
  induction a,b using Quotient.inductionOn₂
  rename_i a b
  rw [Action.routeMul_mk]
  change (⟨g*h,Quotient.mk _
      ((((b.trans (a.map ((A.prod B).move h).continuous)).cast rfl
        ((A.prod B).mul g h (x,y))).map continuous_fst))⟩ : A.Routes x) =
    A.routeMul x ⟨g,Quotient.mk _ (a.map continuous_fst)⟩
      ⟨h,Quotient.mk _ (b.map continuous_fst)⟩
  rw [Action.routeMul_mk]
  apply congrArg (fun c : Path x (A.move (g*h) x) => (⟨g*h,Quotient.mk _ c⟩ : A.Routes x))
  apply Path.ext
  funext u
  simp only [Path.map_coe,Path.cast_coe,Function.comp_apply,Path.trans_apply]
  split <;> rfl

def orbitMulEquiv :
    FundamentalGroup (A.prod B).Space ((A.prod B).project (x,y)) ≃* A.Routes x where
  toEquiv := orbitEquiv A B x y free
  map_mul' g h := by
    let D := (A.prod B).deck (fun g a e => free g a.2 (congrArg Prod.snd e))
    let C := closeEquiv D (x,y)
    have e : C.symm (g*h) = (A.prod B).routeMul (x,y) (C.symm g) (C.symm h) := by
      apply C.injective
      rw [C.apply_symm_apply]
      change g*h = close D (x,y) (Route.mul D (x,y) (C.symm g) (C.symm h))
      rw [close_mul]
      change g*h = C (C.symm g) * C (C.symm h)
      rw [C.apply_symm_apply,C.apply_symm_apply]
    change leftRoute A B x y (C.symm (g*h)) =
      A.routeMul x (leftRoute A B x y (C.symm g)) (leftRoute A B x y (C.symm h))
    rw [e,leftRoute_mul]


/-- The endpoint group structure transported along the comparison. Its multiplication is
the intrinsic translated path composition. -/
def routesGroup : Group (A.Routes x) :=
  (orbitMulEquiv A B x y free).symm.toEquiv.group

theorem routesGroup_mul (a b : A.Routes x) :
    @Mul.mul _ (routesGroup A B x y free).toMul a b = A.routeMul x a b := by
  let E := orbitMulEquiv A B x y free
  change E (E.symm a * E.symm b) = _
  rw [map_mul,E.apply_symm_apply,E.apply_symm_apply]
  rfl

def orbitGroupEquiv :
    @MulEquiv (FundamentalGroup (A.prod B).Space ((A.prod B).project (x,y)))
      (A.Routes x) inferInstance (routesGroup A B x y free).toMul :=
  by
    letI : Mul (A.Routes x) := (routesGroup A B x y free).toMul
    refine ⟨orbitEquiv A B x y free, ?_⟩
    intro g h
    let E := orbitEquiv A B x y free
    change E (g*h) = E (E.symm (E g) * E.symm (E h))
    rw [E.symm_apply_apply,E.symm_apply_apply]

end Product

section Faithful
variable {Y : Type*} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  [SimplyConnectedSpace Y] [T2Space Y] [Finite P] [T2Space X]

def faithfulOrbitMulEquiv (f : P →* Y) (h : Function.Injective f) (x : X) (y : Y) :
    FundamentalGroup (A.prod (Action.leftRegular P Y f)).Space
      ((A.prod (Action.leftRegular P Y f)).project (x,y)) ≃* A.Routes x :=
  orbitMulEquiv A (Action.leftRegular P Y f) x y (Action.leftRegular_free P Y f h)

end Faithful

end LeanK6.PeriodMaps.Sphere.Geo.Endpoint
