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

public import LeanK6.Rigidity.BoundaryForms.Maps

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms
open Cochain Canonical Moduli Elliptic Topology Filter
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

structure Slice {m n r : ℕ} [NeZero r] (hm : 2 ≤ m) (hn : 2 ≤ n) (f : Twisted m r →* Twisted n r) where
  base : (rootAtlas m r).Orb ⥤ (rootAtlas n r).Orb
  lift : Labelled m r → Labelled n r
  act : ∀ g x, lift (g • x) = f g • lift x
  hol : (stack r hm).K.Hol (stack r hn).K lift
  square : Point.map (A := labelled m r) (B := labelled n r) ⟨f,lift,act⟩ ⋙ rootModel hn =
    rootModel hm ⋙ base

namespace Slice

variable {m n l r : ℕ} [NeZero r] {hm : 2 ≤ m} {hn : 2 ≤ n} {hl : 2 ≤ l}
    {f : Twisted m r →* Twisted n r} {g : Twisted n r →* Twisted l r} (F : Slice hm hn f)


def chart : Cover.Map (labelled m r) (labelled n r) := ⟨f,F.lift,F.act⟩

def iso : rootModel hm ⋙ F.base ≅ Point.map F.chart ⋙ rootModel hn :=
  eqToIso F.square.symm

def compare (p : Labelled m r) : F.base.obj (rootPoint p.proj) ⟶ rootPoint (F.lift p).proj :=
  F.iso.hom.app (modelPoint p)

theorem agrees (p : Labelled m r) : F.base.obj (rootPoint p.proj) = rootPoint (F.lift p).proj :=
  congrArg (fun G => G.obj (modelPoint p)) F.square.symm

theorem compare_eq (p : Labelled m r) : F.compare p = eqToHom (F.agrees p) :=
  eqToHom_app F.square.symm (modelPoint p)

theorem admissible : (rootCanonical hm).Admissible (rootCanonical hn) F.base :=
  (rootNormalized hm).descend_map (rootNormalized hn) F.square
    (Point.admissible theory (stack r hm) F.hol)

theorem paths (p q : Labelled m r) (b : rootPoint p.proj ⟶ rootPoint q.proj) :
    root_paths hn (F.lift p) (F.lift q)
      (Groupoid.inv (F.compare p) ≫ F.base.map b ≫ F.compare q) = f (root_paths hm p q b) := by
  have e := F.iso.hom.naturality (modelEdge p q (root_paths hm p q b))
  change F.base.map ((rootModel hm).map (modelEdge p q (root_paths hm p q b))) ≫ F.compare q =
    F.compare p ≫ (rootModel hn).map (modelEdge (F.lift p) (F.lift q) (f (root_paths hm p q b))) at e
  rw [root_model_inv] at e
  rw [e,← Category.assoc,Groupoid.inv_comp,Category.id_comp,root_model_map]

def identity (r : ℕ) [NeZero r] (hm : 2 ≤ m) : Slice hm hm (MonoidHom.id (Twisted m r)) where
  base := 𝟭 _
  lift := id
  act _ _ := rfl
  hol _ := ⟨id,contDiffAt_id,rfl,Eventually.of_forall (fun _ => rfl)⟩
  square := rfl

def comp (G : Slice hn hl g) : Slice hm hl (g.comp f) where
  base := F.base ⋙ G.base
  lift p := G.lift (F.lift p)
  act t p := by rw [F.act,G.act]; rfl
  hol := F.hol.comp G.hol
  square := by
    refine Eq.trans ?_ ((congrArg (fun H => Point.map F.chart ⋙ H) G.square).trans
      (congrArg (fun H => H ⋙ G.base) F.square))
    exact CategoryTheory.Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

def marking (r : ℕ) [NeZero r] (hm : 2 ≤ m) (c : Disk m) : Slice hm hm (conjDisk r c) where
  base := (rootMarking r c).induced
  lift p := c • p
  act := Labelled.move_smul c
  hol := move_hol c hm
  square := model_marking_eq r hm c

def change {f' : Twisted m r →* Twisted n r} (e : f = f') : Slice hm hn f' := e ▸ F

end Slice


end LeanK6.Divisibility.RootForms
end
