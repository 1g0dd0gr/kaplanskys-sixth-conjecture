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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.AffinePullback

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

namespace RelativeChart

open Windows Data.Moving FamilyOf

variable {m : ℕ} {T : Tree m} {d : Data m X.unop} (hm : 2 ≤ m) (h : d.Fits T) (q : Slot T)

theorem on_model (x : Pair hm h q Y) :
    ∃ v : space Y ⟶ space (Window.patch hm q),
      view hm h q x ≫ total hm d = v ≫ Window.onto hm q := by
  let p := ofPlane hm (h.push x.1.unop.hom.toRingHom) q x.2
  obtain ⟨g,k⟩ := (Window.image_iff (X:=Y) hm q p).mp
    ((opening_iff hm p q).mpr ⟨h.push _,
      (test_iff hm (h.push x.1.unop.hom.toRingHom) q p).mpr ⟨x.2,accepts _ _ _ _⟩⟩)
  refine ⟨send g,(classify (Models.next hm) _).injective ?_⟩
  exact (classify_raw hm d x.1 p).trans (k.trans (Window.classify_onto hm q g).symm)

def top : space (patch hm h q) ⟶ space (Window.patch hm q) :=
  (on_model hm h q (values hm h q _ (𝟙 _))).choose

theorem square : ι hm h q ≫ total hm d = top hm h q ≫ Window.onto hm q :=
  (on_model hm h q (values hm h q _ (𝟙 _))).choose_spec

theorem factors (f : Y ⟶ X) (p : Data.Moving (imageOf d f))
    (k : IsUnit (test hm p q)) :
    ∃ a : Y ⟶ patch hm h q, send a ≫ ι hm h q = FamilyOf.raw hm d f (Data.Moving.point p) := by
  obtain ⟨z,l⟩ := (test_iff hm (h.push f.unop.hom.toRingHom) q p).mp k
  refine ⟨(values hm h q Y).symm ⟨f,z⟩,?_⟩
  rw [on_chart,point,Equiv.apply_symm_apply]
  exact congrArg (FamilyOf.raw hm d f) (point_eq.mpr (determines _ _ _ _ _ l)).symm

theorem cartesian : IsPullback (ι hm h q) (top hm h q) (total hm d) (Window.onto hm q) := by
  apply cartesian_of_affine (square hm h q)
  intro Y u v e
  obtain ⟨b,rfl⟩ := send_surjective v
  obtain ⟨f,p,rfl,t⟩ := from_window hm d q u b e
  obtain ⟨a,k⟩ := factors hm h q f p ((opening_iff hm p q).mp t).2
  refine ⟨send a,⟨k,?_⟩,?_⟩
  · have := Window.onto_open hm q
    have l : (send a ≫ top hm h q) ≫ Window.onto hm q = send b ≫ Window.onto hm q := by
      rw [Category.assoc,← square,← Category.assoc,k,e]
    exact over_ext ((cancel_mono (Window.onto hm q).left).mp
      (congrArg (fun r : space Y ⟶ C m => r.left) l))
  · intro w l
    obtain ⟨c,rfl⟩ := send_surjective w
    have r := l.1.trans k.symm
    rw [on_chart,on_chart] at r
    exact congrArg send ((values hm h q Y).injective (injective hm h q r))

instance isOpen : IsOpenImmersion (ι hm h q).left :=
  MorphismProperty.of_isPullback (P:=@IsOpenImmersion)
    ((cartesian hm h q).map (Over.forget _)).flip (Window.onto_open hm q)

end RelativeChart

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
