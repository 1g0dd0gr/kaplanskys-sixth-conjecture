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

public import LeanK6.Rigidity.Cohomology.Sphere.Spokes
public import LeanK6.Rigidity.Cohomology.Geometry.SNCMeridians
public import LeanK6.Rigidity.Cohomology.Sphere.SNCRigidActions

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
open Rotate

section Box
variable {G H A:Type*} [Group G] [Group H] [DecidableEq A]

private def piecewise (S:Finset A) (g:G):A→G := fun i=>if i∈S then g else 1

private theorem contribution (w:A→H) (f:(A→G)→*H) (g:G)
    (h:∀i,f (piecewise {i} g)=w i) (S:Finset A) :
    f (piecewise S g)∈Subgroup.closure (Set.range w):=by
  induction S using Finset.induction_on with
  | empty=>
    rw [show piecewise (∅:Finset A) g=1 from funext fun i=>by simp [piecewise],map_one]
    exact Subgroup.one_mem _
  | @insert i S hi ih=>
    have e:piecewise (insert i S) g=piecewise {i} g * piecewise S g:=by
      funext j
      by_cases v:j=i
      · subst j;simp [piecewise,hi]
      simp [piecewise,v]
    rw [e,map_mul,h]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨i,rfl⟩) ih

private theorem box_commutes (g:G) (i j:A) :
    Commute (piecewise {i} g) (piecewise {j} g):=by
  unfold Commute SemiconjBy
  funext k
  simp only [piecewise,Pi.mul_apply]
  split_ifs<;>simp
end Box

section Dial
variable {G H:Type*} [Group G] [Group H] {A:Type} [Fintype A] [DecidableEq A]
  (g:FundamentalGroup (A→Circle) 1→*G)

private def grid : (A→FundamentalGroup Circle 1)→*G:=
  g.comp (PathClasses.pi (Y:=fun _:A=>Circle) 1).toMonoidHom

private theorem slot (i:A) :
    grid g (piecewise {i} (loop positiveCircle))=g (loop (spoke i)):=by
  have h:piecewise {i} (loop positiveCircle)=fun j=>loop (if j=i then positiveCircle else Path.refl 1):=by
    funext j
    by_cases e:j=i
    · simp [piecewise,e]
    simp [piecewise,e,PathClasses.refl]
  rw [h]
  exact congrArg g (PathClasses.pi_loop (Y:=fun _:A=>Circle) (y:=1)
    (fun j=>if j=i then positiveCircle else Path.refl 1))

theorem full_cycle :
    g (loop driving)∈Subgroup.closure (Set.range (fun i:A=>g (loop (spoke i)))):=by
  have h:=contribution _ (grid g) _ (slot g) Finset.univ
  have q:grid g (fun _=>loop positiveCircle)=g (loop driving):=
    congrArg g (PathClasses.pi_loop (Y:=fun _:A=>Circle) (y:=1) (fun _=>positiveCircle))
  rw [show piecewise (Finset.univ:Finset A) (loop positiveCircle)=fun _=>loop positiveCircle from
        funext fun i=>by simp [piecewise],
      q] at h
  exact h

theorem slot_commute (i j:A):Commute (g (loop (spoke i))) (g (loop (spoke j))):=by
  rw [←slot,←slot]
  exact (box_commutes _ _ _).map (grid g)

theorem torus_lift (ρ:G→*H)
    (h:∀i:A,IsOfFinOrder (ρ (g (loop (spoke i))))): SNC.TorsionLift ρ (g (loop driving)):=by
  refine ⟨Set.range (fun i:A=>g (loop (spoke i))),1,Set.finite_range _,one_ne_zero,?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩;exact slot_commute g i j
  · rintro _ ⟨i,rfl⟩;exact h i
  simpa only [pow_one] using! full_cycle g

end Dial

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


section Link
variable {X:Type*} [TopologicalSpace X] {x y:X}

attribute [local instance] Path.Homotopic.setoid
def slide (p:Path x y): CategoryTheory.Iso (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk y) where
  hom:=⟦p⟧
  inv:=CategoryTheory.Groupoid.inv (FundamentalGroupoid.fromPath (X:=TopCat.of X) (x₀:=x) (x₁:=y) ⟦p⟧)
  hom_inv_id:=CategoryTheory.Groupoid.comp_inv _
  inv_hom_id:=CategoryTheory.Groupoid.inv_comp _

def conjugate (p:Path x y): FundamentalGroup X y →* FundamentalGroup X x:=
  (slide p).conj.symm.toMonoidHom

theorem conjugate_loop (p:Path x y) (q:Path y y):
    conjugate p (loop q) = PointCollisions.around p q:=by
  apply Eq.trans _ (PathClasses.hom (Path.Homotopy.transAssoc p q p.symm)).symm
  apply CategoryTheory.End.ext
  rfl

end Link
section System
variable {A:Type} [Fintype A] [DecidableEq A]
 {B G H:Type*} [Group B] [Group G] [Group H]
 (f:(FundamentalGroup (A→Circle) 1 × B) →* G) (ρ:G→*H)

def position : FundamentalGroup (A→Circle) 1 →* G :=
  f.comp (MonoidHom.inl _ _)

theorem total_lift (b:B)
    (ord:∀i:A,IsOfFinOrder (ρ (f (loop (spoke i),1))))
    (phase:IsOfFinOrder (ρ (f (1,b)))):
    SNC.TorsionLift ρ (f (loop driving,b)):=by
  let l:=fun i:A=>position f (loop (spoke i))
  let S:=insert (f (1,b)) (Set.range l)
  have once (i:A):Commute (l i) (f (1,b)):=by
    apply Commute.map (f:=f) (x:=(loop (spoke i),1)) (y:=(1,b))
    simp [Commute,SemiconjBy]
  refine ⟨S,1,(Set.finite_range l).insert _,one_ne_zero,?_,?_,?_⟩
  · rintro _ (rfl|⟨i,rfl⟩) _ (rfl|⟨j,rfl⟩)
    · exact Commute.refl _
    · exact (once j).symm
    · exact once i
    exact slot_commute _ _ _
  · rintro _ (rfl|⟨i,rfl⟩)
    · exact phase
    exact ord i
  rw [pow_one,show (loop driving,b)=((loop driving,1)*(1,b):FundamentalGroup (A→Circle) 1 × B) by simp,map_mul]
  exact Subgroup.mul_mem _ (Subgroup.closure_mono (Set.subset_insert _ (Set.range l))
    (full_cycle (position f))) (Subgroup.subset_closure (Set.mem_insert _ _))

end System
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


variable {α:Type*} (w:List α) {r:ℝ} {T} (a:T.Thin r)
 (e:Fin w.length≃J) (f:Frames w.length)
 (stem:Path (basepoint w) (projectFramed w (a.orbit e 1,f)))

def Thin.crossing : (FundamentalGroup T.Dials 1 × FundamentalGroup (Frames w.length) f)→*Γ w:=
  (conjugate stem).comp ((push (deck w).cont _).comp
    ((PathClasses.prod (a.orbit e 1) f).toMonoidHom.comp
      ((push (a.orbit e).continuous 1).prodMap (MonoidHom.id _))))

theorem Thin.crossing_loop (u:Path (1:T.Dials) 1) (v:Path f f):
    a.crossing w e f stem (loop u,loop v)=
      atLoop w stem ((u.map (a.orbit e).continuous).prod v):=by
  exact conjugate_loop stem _

theorem Thin.crossing_pos (u:Path (1:T.Dials) 1):
    a.crossing w e f stem (loop u,1)=
      atLoop w stem ((u.map (a.orbit e).continuous).prod (Path.refl f)):=by
  rw [←PathClasses.refl f]
  exact a.crossing_loop w e f stem _ _

theorem Thin.crossing_frame (v:Path f f):
    a.crossing w e f stem (1,loop v)=frameOnlyLoop w (a.orbit e 1) f v stem:=by
  rw [←PathClasses.refl (1:T.Dials),Thin.crossing_loop]
  rfl

variable {K V:Type*} [Field K] [AddCommGroup V] [Module K V]
  (θ:α→Kˣ) (ρ:DiskBraids.colored w →* Module.End K V)
  (N:ℕ) (n:0<N) (ph:∀i,θ i ^ N=1) (kill:∀b∈turns w,(ρ b)^N=1)

include ph kill in
theorem Thin.axis_pow (k:T.Knob):
    (framedAction w θ ρ (a.crossing w e f stem (loop (spoke k),1)))^N=1:=by
  rw [Thin.crossing_pos]
  by_cases h:∃i,T.matchAt k i
  · rw [a.occupied e k h]
    exact rigidLoop_pow w θ ρ N ph kill (Thin.selection e k) (Thin.focus (r:=r) k)
      (a.radius_pos _) (a.disk e k h) f stem
  rw [a.idle e k h]
  exact frameOnlyLoop_pow w θ ρ N ph (a.orbit e 1) f (Path.refl f) stem

include n ph kill in
theorem Thin.motion (v:Path f f) :
    SNC.TorsionLift (framedAuto w θ ρ)
      (atLoop w stem ((driving.map (a.orbit e).continuous).prod v)):=by
  rw [←Thin.crossing_loop]
  refine total_lift (a.crossing w e f stem) _ (loop v) ?_ ?_
  · exact fun k=>(framedAuto_torsionLift w θ ρ N n _
      (a.axis_pow w e f stem θ ρ N ph kill k)).order
  rw [a.crossing_frame]
  exact (framedAuto_torsionLift w θ ρ N n _ (frameOnlyLoop_pow w θ ρ N ph _ _ _ _)).order

end LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
end
