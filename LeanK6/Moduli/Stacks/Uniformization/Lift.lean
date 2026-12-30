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

public import LeanK6.Moduli.Stacks.Uniformization.Projection

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Uniformization
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open Set Filter Topology Metric
open scoped Classical unitInterval ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000
variable {A B C : Orbifold.Atlas} {o x y z : A.Orb} {b : B.Orb}

variable {F : A.Orb ⥤ B.Orb} (h : Charted F) (t : b ⟶ F.obj o)

def loops (F : A.Orb ⥤ B.Orb) (a : b ⟶ F.obj o) : (o ⟶ o) →* (b ⟶ b) where
  toFun g := a ≫ F.map g ≫ inv a
  map_one' := by
    change a ≫ F.map (𝟙 o) ≫ inv a = 𝟙 b
    simp
  map_mul' g k := by
    change a ≫ F.map (g ≫ k) ≫ inv a =
      (a ≫ F.map g ≫ inv a) ≫ (a ≫ F.map k ≫ inv a)
    simp

def through : Sheet o → Sheet b :=
  Quotient.lift (s:=endpoint o) (fun p => arrive (t ≫ F.map p.path)) (by
    intro p q v
    rw [same]
    simpa only [IsIso.inv_comp,Category.assoc,IsIso.inv_hom_id_assoc,
      Functor.map_comp,Functor.map_inv] using h
        (show Vertical (inv p.path ≫ q.path) from v))

def lift : Cover.Map (universal o) (universal b) where
  hom := loops F t
  map := through h t
  equiv g u := by
    obtain ⟨⟨x,p⟩,rfl⟩ := arrive_surjective (o:=o) u
    change arrive (t ≫ F.map (g ≫ p)) =
      arrive ((t ≫ F.map g ≫ inv t) ≫ t ≫ F.map p)
    simp

theorem apply_lift (p : o ⟶ x) :
    (lift h t).map (arrive p) = arrive (t ≫ F.map p) := rfl

def verticalSquare : ChartIso (Point.map (lift h t) ⋙ projection b) (projection o ⋙ F) where
  arrows :=
    { app := fun u =>
        inv (origin ((Point.map (lift h t)).obj u)).path ≫ t ≫ F.map (origin u).path
      naturality := by
        intro u v f
        let p := (origin u).path
        let q := (origin v).path
        let r := (origin ((Point.map (lift h t)).obj u)).path
        let s := (origin ((Point.map (lift h t)).obj v)).path
        let g : o ⟶ o := Point.label f
        change (inv r ≫ (t ≫ F.map g ≫ inv t) ≫ s) ≫ inv s ≫ t ≫ F.map q =
          (inv r ≫ t ≫ F.map p) ≫ F.map (inv p ≫ g ≫ q)
        simp }
  jump u := by
    apply (same _ _).mp
    change arrive (pick ((lift h t).map u.lift)).path = (lift h t).map (arrive (pick u.lift).path)
    rw [picked,picked]

def stackLift {s : Model (universal o)} {r : Model (universal b)}
    (d : s.K.Hol r.K (lift h t).map) : (test s).StackLift (test r) F :=
  ⟨lift h t,d,verticalSquare h t⟩

end LeanK6.Divisibility.Uniformization
end

