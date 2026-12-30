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

public import LeanK6.Moduli.RootStacks.IteratedMaps.Compose

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600


open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootTransfer
open Cochain Moduli RootForms
open scoped RealInnerProductSpace CategoryTheory.Prod
attribute [local instance] InnerProductSpace.complexToReal

variable {D : Type} [Groupoid.{0} D] {m n t s a r : ℕ} [NeZero r]
  {hm : 2 ≤ m} {hn : 2 ≤ n}

namespace Axis

theorem first (D : Type) [Groupoid.{0} D] (r : ℕ) [NeZero r] (hm : 2 ≤ m) :
    Axis (D:=D) (n:=m) (r:=r) hm (CategoryTheory.Prod.fst _ _) := by
  intro d d' γ E ss b p v
  exact (E.parallel_id _ _).symm

variable {U : (rootAtlas m r).Orb × D ⥤ (rootAtlas n r).Orb}

theorem along (h : Axis hm U) {d d' : D} (γ : d ⟶ d') :
    Carries hm (alongPath U γ) := h γ

theorem post (h : Axis hm U) (T : (rootAtlas n r).Orb ⥤ (rootAtlas t r).Orb)
    (sem : ∀ E : LocalSystem (rootAtlas t r).Orb, E.Semisimple → (E.pull T).Semisimple) :
    Axis hm (U ⋙ T) :=
  fun γ => (h.along γ).post T sem

variable {C : Type} [Groupoid.{0} C] (P : D ⥤ C)
    (V : (rootAtlas n r).Orb × C ⥤ (rootAtlas t r).Orb)

abbrev join (U : (rootAtlas m r).Orb × D ⥤ (rootAtlas n r).Orb) :=
  U.prod' (CategoryTheory.Prod.snd _ _ ⋙ P) ⋙ V

theorem fiber (d : D) :
    atPoint (join P V U) d = atPoint U d ⋙ atPoint V (P.obj d) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro x y p
  apply heq_of_eq
  change V.map (U.map (p ×ₘ 𝟙 d) ×ₘ P.map (𝟙 d)) =
    V.map (U.map (p ×ₘ 𝟙 d) ×ₘ 𝟙 _)
  rw [P.map_id]

theorem factor {d d' : D} (γ : d ⟶ d') (x : (rootAtlas m r).Orb) :
    HEq ((alongPath (join P V U) γ).app x)
      ((CategoryTheory.Functor.whiskerRight (alongPath U γ) (atPoint V (P.obj d)) ≫
        CategoryTheory.Functor.whiskerLeft (atPoint U d') (alongPath V (P.map γ))).app x) := by
  apply heq_of_eq
  change V.map (U.map (𝟙 x ×ₘ γ) ×ₘ P.map γ) =
    V.map (U.map (𝟙 x ×ₘ γ) ×ₘ 𝟙 _) ≫ V.map (𝟙 _ ×ₘ P.map γ)
  rw [← V.map_comp]
  exact congrArg V.map (Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm)

theorem extend {f : Twisted m r →* Twisted n r}
    (h : Axis hm U) (realizes : ∀ d, ∃ F : Slice hm hn f, F.base = atPoint U d)
    (k : Axis hn V)
    (sem : ∀ c (E : LocalSystem (rootAtlas t r).Orb), E.Semisimple →
      (E.pull (atPoint V c)).Semisimple) : Axis hm (join P V U) := by
  intro d d' γ
  have first := (h.along γ).post (atPoint V (P.obj d)) (sem (P.obj d))
  have last := (k.along (P.map γ)).at_slice (realizes d') (sem (P.obj d)) (sem (P.obj d'))
  exact (first.trans last).replace (fiber P V d) (fiber P V d') (factor P V γ)

end Axis

end LeanK6.Divisibility.RootTransfer
end
