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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.Family
public import LeanK6.Moduli.Stacks.GroupoidEquivalence.Frame

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootComparison
open CategoryTheory LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical

variable {A B : Orbifold.Atlas} {Y Z W : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W]

structure Correspondence (A B : Orbifold.Atlas) where
  X : Type
  [top : TopologicalSpace X]
  base : C(X,A.Obj)
  over : C(X,B.Obj)
  left : GroupoidEquivalence.Sections base
  right : GroupoidEquivalence.Sections over
  code : ∀ x y : X, (base x ⟶ base y) ≃ (over x ⟶ over y)
  code_id : ∀ x, code x x (𝟙 _) = 𝟙 _
  code_comp : ∀ x y z (f : base x ⟶ base y) (g : base y ⟶ base z),
    code x z (f ≫ g) = code x y f ≫ code y z g

attribute [instance] Correspondence.top

structure Span (A B : Orbifold.Atlas) extends Correspondence A B where
  continuous_iff : ∀ {Y : Type} [TopologicalSpace Y] (x y : C(Y,X)) (a : ∀ t, base (x t) ⟶ base (y t)),
    Continuous (fun t => pack (a t)) ↔ Continuous (fun t => pack (code (x t) (y t) (a t)))

namespace Span
variable (P : Span A B)

def symm : Span B A where
  X := P.X
  base := P.over
  over := P.base
  left := P.right
  right := P.left
  code x y := (P.code x y).symm
  code_id x := (P.code x x).symm_apply_eq.mpr (P.code_id x).symm
  code_comp x y z f g := by
    apply (P.code x z).symm_apply_eq.mpr
    rw [P.code_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  continuous_iff x y a := by
    simpa only [Equiv.apply_symm_apply] using
      (P.continuous_iff x y (fun t => (P.code _ _).symm (a t))).symm

theorem near_iff {x y : Y → P.X} {t : Y} (hx : Near x t) (hy : Near y t)
    (a : ∀ t, P.base (x t) ⟶ P.base (y t)) :
    ArrowNear A a t ↔ ArrowNear B (fun s => P.code (x s) (y s) (a s)) t := by
  obtain ⟨u,hu,fu⟩ := hx
  obtain ⟨v,hv,fv⟩ := hy
  constructor <;> rintro ⟨w,hw,fw⟩
  all_goals
    let s := u ∩ v ∩ w
    let p : C(s,P.X) := ⟨fun z => x z,continuousOn_iff_continuous_domRestrict.mp
      (fu.mono fun _ h => h.1.1)⟩
    let q : C(s,P.X) := ⟨fun z => y z,continuousOn_iff_continuous_domRestrict.mp
      (fv.mono fun _ h => h.1.2)⟩
    have he := P.continuous_iff p q (fun t => a t)
    have hf := continuousOn_iff_continuous_domRestrict.mp (fw.mono (show s ⊆ w from inter_subset_right))
    exact ⟨s,inter_mem (inter_mem hu hv) hw,continuousOn_iff_continuous_domRestrict.mpr
      (by first | exact he.mp hf | exact he.mpr hf)⟩

structure Match (a : A.Obj) (b : B.Obj) where
  point : P.X
  src : P.base point = a
  tgt : P.over point = b

namespace Match
variable {P} {a a' a'' : A.Obj} {b b' b'' : B.Obj}

def atFrame (P : Span A B) (x : P.X) : P.Match (P.base x) (P.over x) := ⟨x,rfl,rfl⟩

def symm (r : P.Match a b) : P.symm.Match b a := ⟨r.point,r.tgt,r.src⟩

def map (r : P.Match a b) (s : P.Match a' b') (f : a ⟶ a') : b ⟶ b' :=
  eqToHom r.tgt.symm ≫ P.code r.point s.point (eqToHom r.src ≫ f ≫ eqToHom s.src.symm) ≫ eqToHom s.tgt

@[simp] theorem map_atFrame (x y : P.X) (f : P.base x ⟶ P.base y) :
    (atFrame P x).map (atFrame P y) f = P.code x y f := by
  simp [map,atFrame]

@[simp] theorem map_id (r : P.Match a b) : r.map r (𝟙 _) = 𝟙 _ := by
  rcases r with ⟨x,rfl,rfl⟩
  simp [map,P.code_id]

theorem map_comp (r : P.Match a b) (s : P.Match a' b') (t : P.Match a'' b'')
    (f : a ⟶ a') (g : a' ⟶ a'') : r.map t (f ≫ g) = r.map s f ≫ s.map t g := by
  rcases r with ⟨x,rfl,rfl⟩
  rcases s with ⟨y,rfl,rfl⟩
  rcases t with ⟨z,rfl,rfl⟩
  simp [map,P.code_comp]

@[simp] theorem map_inv (r : P.Match a b) (s : P.Match a' b') (f : a ⟶ a') :
    s.map r (inv f) = inv (r.map s f) := by
  apply IsIso.eq_inv_of_hom_inv_id
  rw [← map_comp _ s,IsIso.hom_inv_id,map_id]

@[simp] theorem map_symm (r : P.Match a b) (s : P.Match a' b') (f : a ⟶ a') :
    r.symm.map s.symm (r.map s f) = f := by
  rcases r with ⟨x,rfl,rfl⟩
  rcases s with ⟨y,rfl,rfl⟩
  simp [map,symm,Span.symm]

theorem pack_eq (r : P.Match a b) (s : P.Match a' b') (f : a ⟶ a') :
    pack (r.map s f) =
    pack (P.code r.point s.point (eqToHom r.src ≫ f ≫ eqToHom s.src.symm)) := by
  rcases r with ⟨x,rfl,rfl⟩
  rcases s with ⟨y,rfl,rfl⟩
  simp [map]

theorem pack_cast {X : Type} [Groupoid.{0} X] {x y u v : X} (hx : x = u) (hy : y = v) (f : u ⟶ v) :
    pack (eqToHom hx ≫ f ≫ eqToHom hy.symm) = pack f := by
  subst u v
  simp

theorem near {x y : Y → A.Obj} {u v : Y → B.Obj}
    (r : ∀ s, P.Match (x s) (u s)) (q : ∀ s, P.Match (y s) (v s))
    (f : ∀ s, x s ⟶ y s) {t : Y} (hr : Near (fun s => (r s).point) t)
    (hq : Near (fun s => (q s).point) t) :
    ArrowNear A f t ↔ ArrowNear B (fun s => (r s).map (q s) (f s)) t := by
  have e := P.near_iff hr hq (fun s => eqToHom (r s).src ≫ f s ≫ eqToHom (q s).src.symm)
  have ea := funext (fun s => pack_cast (r s).src (q s).src (f s))
  have eb := funext (fun s => (r s).pack_eq (q s) (f s))
  unfold ArrowNear at e ⊢
  rw [ea,← eb] at e
  exact e

end Match
end Span

end LeanK6.Divisibility.RootComparison
end
