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

public import LeanK6.Rigidity.BoundaryForms.Faces
public import LeanK6.Rigidity.BoundaryStrata.ThreePoint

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
open LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.Statements.Boundary LeanK6.TraceBounds.AntipodeTrace Unpack
open DiskBraids DiskBraids.Cable Moduli BoundaryRigidity
open scoped unitInterval TensorProduct

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  (sem : Semisimple (u.T.comp D.disk))

variable (hp : 5 ≤ p.length)
local notation "Z" => fun i => cls (u.pull (Vertex.push D i))

include sem in
theorem vertex_face (i : Vertex D) (d : Partition (Vertex.arity D i))
    (hl : (Z) (some (Vertex.left D hp i d)) = 0)
    (hr : (Z) (some (Vertex.right D hp i d)) = 0) :
    let ht := Vertex.two D hp i
    let f := Vertex.cover D i
    let τ := u.T.comp (Vertex.push D i)
    (system ht (τ.comp f)).pullH (rootFace (Vertex.size D hp i) d r)
      (orderedPull ht τ f ((Z) i)) = 0 := by
  intro ht f τ
  let e := Vertex.size D hp i
  apply trivalent_slices e d ht (τ.comp f) (Vertex.semisimple_cover D hp (spheres r) sem i)
    (Cochain.restrict τ f ((Z) i))
  · let l := ((Vertex.push D i).comp f).comp ((faceHom r e d).comp (MonoidHom.inl _ _))
    have eq : l = Vertex.push D (some (Vertex.left D hp i d)) :=
      MonoidHom.ext (fun x => congrArg ((Vertex.push D i).comp f) (face_left e d x))
    change cls (u.pull l) = 0
    rw [eq]
    exact hl
  · let k := ((Vertex.push D i).comp f).comp ((faceHom r e d).comp (MonoidHom.inr _ _))
    have eq : k = Vertex.push D (some (Vertex.right D hp i d)) :=
      MonoidHom.ext (fun y => congrArg ((Vertex.push D i).comp f) (face_right e d y))
    change cls (u.pull k) = 0
    rw [eq]
    exact hr

def OnFour := ∀ i hi c, FourSliceZero D sem i hi c

def OnTerminal := ∀ i hi c, FourTerminalZero D sem i hi c

include hp in
theorem tree_zero_terminal (four : OnTerminal D sem) (i : Vertex D) : (Z) i = 0 := by
  induction hn : Vertex.arity D i using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    have low := Vertex.two D hp i
    have size := Vertex.size D hp i
    by_cases tri : Vertex.arity D i = 3
    · exact ThreePoint.pull_zero low (size.trans tri) (Vertex.cover D i)
        (Vertex.cover_onto D i) (u.T.comp (Vertex.push D i)) ((Z) i)
    by_cases quad : Vertex.arity D i = 4
    · refine (class_zero _).mpr (BoundaryRigidity.quad_principal D (spheres r) sem hp ?_ i quad)
      intro k hk c _
      exact (four_zero_iff D sem k hk c).mp
        (FourTerminalZero.arrival D sem k hk c (four k hk c))
    have high : 5 ≤ Vertex.arity D i := by omega
    refine detect_faces size high (Vertex.cover D i) (Vertex.cover_onto D i)
      _ (Vertex.semisimple_push D hp (spheres r) sem i) _ low (fun d => ?_)
    have few := d.property.1
    have many := d.property.2.1
    apply vertex_face D sem hp i d
    · refine ih _ ?_ (some (Vertex.left D hp i d)) rfl
      change big size d+1 < n
      rw [big_size]
      omega
    · refine ih _ ?_ (some (Vertex.right D hp i d)) rfl
      change small size d+1 < n
      rw [small_size]
      omega

include hp in
theorem tree_zero (four : OnFour D sem) (i : Vertex D) : (Z) i = 0 :=
  tree_zero_terminal D sem hp
    (fun k hk c => FourSliceZero.terminal D sem k hk c (four k hk c)) i

include hp in
theorem boundary_principal [Finite (G ⧸ D.disk.range)] (four : OnFour D sem) : u.Principal :=
  u.finite_index D.disk.range ((class_zero _).mp (tree_zero D sem hp four none))


end LeanK6.Divisibility.RootForms
end
