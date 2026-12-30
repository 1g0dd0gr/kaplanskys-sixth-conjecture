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

public import LeanK6.Rigidity.Cohomology.Sphere.Motion
public import LeanK6.Rigidity.Cohomology.Sphere.SNCMoving

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
open Filter Set Metric
open scoped Classical Topology BigOperators unitInterval
set_option maxHeartbeats 670000
set_option maxRecDepth 4400
set_option synthInstance.maxHeartbeats 135000
set_option linter.unusedSectionVars false
variable {J:Type} [Fintype J] {z:J→ℂ→ℂ} (T:ExpansionData z)

open LeanK6.PeriodMaps.Atlas PathClasses
open LeanK6.ColoredSpheres.Braid DiskBraids
open LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts
open Rotate


open CategoryTheory
section
variable {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y] {o x y z:X}

theorem stem_stem (p:Path o x) (q:Path x y) (l:Path y y):
    PointCollisions.around (p.trans q) l=PointCollisions.around p ((q.trans l).trans q.symm):=by
  rw [PointCollisions.around,PointCollisions.around,Path.trans_symm]
  apply CategoryTheory.End.ext
  change (((slide p).hom ≫ (slide q).hom) ≫ (loop l).asHom) ≫
      ((slide q).inv ≫ (slide p).inv)=
    ((slide p).hom ≫ (((slide q).hom ≫ (loop l).asHom) ≫ (slide q).inv)) ≫ (slide p).inv
  simp only [CategoryTheory.Category.assoc]

theorem replace_loop {x y:X} (p:Path o x) (a:Path x x) (b:Path y y) (e:∀t,a t=b t):
    ∃q:Path o y, PointCollisions.around p a=PointCollisions.around q b:=by
  have h:x=y:=a.source.symm.trans ((e 0).trans b.source)
  subst y
  exact ⟨p,congrArg (PointCollisions.around p) (Path.ext (funext e))⟩

theorem follow {f g:C(Y,X)} (H:ContinuousMap.Homotopy f g) {y:Y}
    (p:Path o (f y)) (a:Path y y):
    ∃q:Path o (g y),PointCollisions.around p (a.map f.continuous)=
      PointCollisions.around q (a.map g.continuous):=by
  refine ⟨p.trans (movingStem H y),?_⟩
  rw [stem_stem,←conjugate_loop,←conjugate_loop]
  obtain ⟨h⟩:=moving_conjugate H a
  exact congrArg _ (PathClasses.hom h).symm

end
end LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
open Filter Set Metric
open scoped Classical Topology BigOperators unitInterval
set_option maxHeartbeats 670000
set_option maxRecDepth 4400
set_option synthInstance.maxHeartbeats 135000
set_option linter.unusedSectionVars false
variable {J:Type} [Fintype J] {z:J→ℂ→ℂ} (T:ExpansionData z)

open LeanK6.PeriodMaps.Atlas PathClasses
open LeanK6.ColoredSpheres.Braid DiskBraids
open LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts
open Rotate

variable {α:Type*} (w:List α) {r R:ℝ} {T} (a:T.Thin r) (valid:T.Valid R)
 (e:Fin w.length≃J) (frames:C(Parameter R,Frames w.length))
 {t:Parameter R} (p:Path t t) (positive:∀u,(p u).val=(r:ℂ)*(positiveCircle u:ℂ))
 (stem:Path (basepoint w) (projectFramed w (T.framedMark e valid frames t)))

include positive in
theorem Thin.reduce :
    ∃s:Path (basepoint w) (projectFramed w (a.orbit e 1,frames t)),
    atLoop w stem (p.map (T.framedMark e valid frames).continuous)=
      a.crossing w e (frames t) s (loop driving,loop (p.map frames.continuous)):=by
  let q:C(Ordered w.length,ColoredDisk.FramedLifts.Space w):=⟨projectFramed w,(deck w).cont⟩
  let y:=(T.framedHomotopy e valid frames).symm
  let H:=(ContinuousMap.Homotopy.refl q).comp y
  obtain ⟨c,d⟩:=follow H stem p
  let u:=(driving.map (a.orbit e).continuous).prod (p.map frames.continuous)
  have eq (v:I):(q.comp (T.framedJet e valid frames)) (p v)=q (u v):=by
    apply congrArg q
    apply Prod.ext
    · apply Subtype.ext
      funext i
      change ((T.framedJet e valid frames (p v)).1).val i=
          (a.orbit e (driving v)).val i
      rw [framedJet_position,positive,Thin.all]
    rfl
  obtain ⟨s,h⟩:=replace_loop c (p.map (q.comp (T.framedJet e valid frames)).continuous)
    (u.map q.continuous) eq
  refine ⟨s,?_⟩
  rw [Thin.crossing_loop]
  exact d.trans h

variable {K V:Type*} [Field K] [AddCommGroup V] [Module K V]
  (θ:α→Kˣ) (ρ:DiskBraids.colored w →* Module.End K V)
  (N:ℕ) (n:0<N) (ph:∀i,θ i ^ N=1) (kill:∀b∈turns w,(ρ b)^N=1)

include a positive n ph kill in
theorem Thin.marked :
    SNC.TorsionLift (framedAuto w θ ρ)
      (atLoop w stem (p.map (T.framedMark e valid frames).continuous)):=by
  obtain ⟨s,d⟩:=a.reduce w valid e frames p positive stem
  rw [d,Thin.crossing_loop]
  exact a.motion w e _ s θ ρ N n ph kill _

end LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
end
