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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.Presentation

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

def Covers (A : Orbifold.Atlas) {N : Type} [TopologicalSpace N] (f : C(N,A.Obj)) : Prop :=
  ∀ a : A.Obj, ∃ u : Set A.Obj, IsOpen u ∧ a ∈ u ∧ ∃ s : C(u,N),
    ∃ p : ∀ t, f (s t) ⟶ t.val, Continuous (fun t => pack (p t))

namespace Reindex
variable {N : Type} [TopologicalSpace N]

structure Point (A : Orbifold.Atlas) (f : C(N,A.Obj)) where
  val : N

variable (A : Orbifold.Atlas) (f : C(N,A.Obj))

instance groupoid : Groupoid.{0} (Point A f) where
  Hom u v := f u.val ⟶ f v.val
  id u := 𝟙 (f u.val)
  comp p q := p ≫ q
  inv p := inv p
  assoc p q r := Category.assoc p q r
  id_comp p := Category.id_comp p
  comp_id p := Category.comp_id p
  inv_comp p := IsIso.inv_hom_id p
  comp_inv p := IsIso.hom_inv_id p

instance topology : TopologicalSpace (Point A f) := TopologicalSpace.induced Point.val inferInstance

def homeo : Point A f ≃ₜ N where
  toFun := Point.val
  invFun n := ⟨n⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

def forget : Point A f ⥤ A.Obj where
  obj x := f x.val
  map a := a

def coords (p : Orbifold.Arrow (Point A f)) :
    Point A f × Point A f × Orbifold.Arrow A.Obj :=
  (p.src,p.tgt,pack ((forget A f).map p.hom))

instance arrows : TopologicalSpace (Orbifold.Arrow (Point A f)) :=
  TopologicalSpace.induced (coords A f) inferInstance

theorem coords_cont : Continuous (coords A f) := continuous_induced_dom

theorem cont_forget : Continuous (forget A f).obj :=
  f.continuous.comp (homeo A f).continuous

theorem cont_arrows {x y : Y → Point A f} (p : ∀ t, x t ⟶ y t) :
    Continuous (fun t => pack (p t)) ↔
      Continuous x ∧ Continuous y ∧ Continuous (fun t => pack ((forget A f).map (p t))) := by
  constructor
  · intro h
    have k := (coords_cont A f).comp h
    exact ⟨k.fst,k.snd.fst,k.snd.snd⟩
  rintro ⟨h,k,e⟩
  exact continuous_induced_rng.mpr (h.prodMk (k.prodMk e))

def atlas : Orbifold.Atlas where
  Obj := Point A f
  source := (coords_cont A f).fst
  target := (coords_cont A f).snd.fst
  unit := (cont_arrows A f _).mpr ⟨continuous_id,continuous_id,A.unit.comp (cont_forget A f)⟩

instance regular [Regular A] : Regular (atlas A f) where
  comp p q hp hq := by
    have u := (cont_arrows A f p).mp hp
    have v := (cont_arrows A f q).mp hq
    exact (cont_arrows A f _).mpr ⟨u.1,v.2.1,Regular.comp _ _ u.2.2 v.2.2⟩
  inv p hp := by
    have u := (cont_arrows A f p).mp hp
    refine (cont_arrows A f _).mpr ⟨u.2.1,u.1,?_⟩
    simp only [Functor.map_inv]
    exact Regular.inv _ u.2.2

def chart : Atlas.Map (atlas A f) A where
  base := forget A f
  objects := cont_forget A f
  arrows := (coords_cont A f).snd.snd

end Reindex

end LeanK6.Divisibility.RootComparison
end
