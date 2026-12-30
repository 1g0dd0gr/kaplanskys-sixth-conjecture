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

public import LeanK6.Rigidity.Cohomology.Sphere.Circles
public import LeanK6.Rigidity.Cohomology.Sphere.SNCFrameWinding
public import LeanK6.Rigidity.Cohomology.Sphere.FramedSpherical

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

def corePoint (r R:ℝ) (hr:0<r) (lt:r<R) : Parameter R :=
  ⟨r,by
    refine ⟨?_,Complex.ofReal_ne_zero.mpr hr.ne'⟩
    simpa [Metric.mem_ball,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] using! lt⟩

theorem centerCircle (r R:ℝ) (hr:0<r) (lt:r<R) :
    ∃p:Path (corePoint r R hr lt) (corePoint r R hr lt),
      ∀t,(p t).val=(r:ℂ)*(positiveCircle t:ℂ):=by
  have h (t:I):(r:ℂ)*(positiveCircle t:ℂ) ∈ parameterSet R := by
    refine ⟨?_,mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Circle.coe_ne_zero _)⟩
    simpa [Metric.mem_ball,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] using! lt
  let p:Path (corePoint r R hr lt) (corePoint r R hr lt) :=
    ⟨⟨fun t=>⟨_,h t⟩,Continuous.subtype_mk (continuous_const.mul
        (continuous_subtypeVal.comp positiveCircle.continuous)) _⟩,
      Subtype.ext (by change (r:ℂ)*(positiveCircle 0:ℂ)=r; simp),
      Subtype.ext (by change (r:ℂ)*(positiveCircle 1:ℂ)=r; simp)⟩
  exact ⟨p,fun _=>rfl⟩

variable {α:Type*} (w:List α) {K V:Type*} [Field K] [AddCommGroup V] [Module K V]
  (θ:α→Kˣ) (ρ:DiskBraids.colored w →* Module.End K V)
  (N:ℕ) (n:0<N) (ph:∀i,θ i ^ N=1) (kill:∀b∈turns w,(ρ b)^N=1)

def Reads (e:Fin w.length≃J) (z v:J→ℂ→ℂ) (r:ℝ) {x:Ordered w.length} (q:Path x x):Prop :=
  ∀ u i, let t:ℂ:=(r:ℂ)*(positiveCircle u:ℂ)
         ((q u).1.val i=z (e i) t) ∧ ((q u).2 i).val=v (e i) t

def Condition (e:Fin w.length≃J) (z v:J→ℂ→ℂ) (r:ℝ):Prop :=
  ∀ {x:Ordered w.length} (q:Path x x), Reads w e z v r q →
  ∀ stem:Path (basepoint w) (projectFramed w x),
    SNC.TorsionLift (framedAuto w θ ρ) (atLoop w stem q)

include n ph kill in
theorem circles_of_read (e : Fin w.length ≃ J) (v : J → ℂ → ℂ)
    (R : ℝ) (valid : T.Valid R) (frames : C(Parameter R, Frames w.length))
    (hv : ∀ t i, (frames t i).val = v (e i) t.val) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Condition w θ ρ e z v r := by
  filter_upwards [T.eventually_thin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds valid.1)]
    with r thin lt
  obtain ⟨p,pos⟩:=centerCircle r R thin.pos lt
  intro x q h stem
  let m:=T.framedMark e valid frames
  have eq (u:I):q u=(p.map m.continuous) u:=by
    change q u=T.framedMark e valid frames (p u)
    apply Prod.ext
    · apply Subtype.ext
      funext i
      rw [framedMark_position,pos]
      exact (h u i).1
    · funext i
      apply Subtype.ext
      change ((q u).2 i).val=(frames (p u) i).val
      rw [hv,pos]
      exact (h u i).2
  obtain ⟨s,h⟩:=replace_loop stem (q.map (deck w).cont)
    ((p.map m.continuous).map (deck w).cont) (fun u=>congrArg (projectFramed w) (eq u))
  rw [atLoop,h]
  exact thin.marked w valid e frames p pos s θ ρ N n ph kill

include T n ph kill in
theorem circles (e:Fin w.length≃J) (v:J→ℂ→ℂ)
    (mer:∀i,MeromorphicAt (v i) 0)
    (ne:∀ᶠt in 𝓝[≠](0:ℂ),∀i,v i t≠0) :
    ∀ᶠr in 𝓝[>] (0:ℝ), Condition w θ ρ e z v r:=by
  obtain ⟨R,valid,frames,hv,_⟩:=T.framed_of_meromorphic e v mer ne
  exact T.circles_of_read w θ ρ N n ph kill e v R valid frames hv

end LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids
open Atlas Atlas.PathClasses Geo.Latitude Geo.Petal
open ColoredDisk ColoredDisk.FramedLifts
open Cluster Filter Set Metric Rotate
open scoped Classical Topology unitInterval
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 5700
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5800

/-- The affine chart with the point at infinity listed first. -/
structure Sites {m:ℕ} (B : ByLength m) where
  n : ℕ
  idx : Fin m ≃ Option (Fin (n+2))
  chart : B.Space ≃ₜ F n
  pick : ∀c:ℂ, C({f:B.Space//∀i,c ≠ (chart f).1.val i},Ordered m)
  retract : ∀ c f, B.normalize (pick c f) = f.val
  fixed : ∀ c f i, idx i = none →
    ((pick c f).1).val i=0 ∧ ((pick c f).2 i).val=((chart f.val).2 0).val
  move : ∀ c f i j, idx i=some j →
    ((pick c f).1).val i=mobius c ((chart f.val).1.val j) ∧
    ((pick c f).2 i).val = -(mobius c ((chart f.val).1.val j))^2 *
      ((chart f.val).2 j.succ).val

def mkSites (n:ℕ) (h:3≤n+3) : Sites (byLength (n+3) h) := by
  refine ⟨n,finSuccEquiv _,Homeomorph.refl _,sectionAt (n:=n),sectionAt_right,?_,?_⟩
  · intro c f i hi
    have e : i=0 := (finSuccEquiv (n+2)).injective (by simpa using! hi)
    subst i
    refine ⟨rfl,?_⟩
    change (1:ℂ) * (f.val.2 0).val = _
    exact one_mul _
  · intro c f i j hi
    have e : i=j.succ := (finSuccEquiv (n+2)).injective (by simpa using! hi)
    subst i
    change (0:ℂ)+1/((f.val.1.val j)-c)=_ ∧
      (f.val.2 j.succ).val * (- (1:ℂ) / ((f.val.1.val j)-c)^2) =
      - (mobius c (f.val.1.val j))^2*(f.val.2 j.succ).val
    simp only [mobius,zero_add,one_div,neg_div,inv_pow,mul_comm]
    exact ⟨rfl, trivial⟩

def sites (m:ℕ) (h:3≤m) : Sites (byLength m h) := by
  match m with
  | 0 | 1 | 2 => omega
  | n+3 => exact mkSites n h

namespace Sites
variable {m:ℕ} {B:ByLength m} (D:Sites B)

def pos (i:Fin (D.n+2)) : C(B.Space,ℂ) :=
  (finiteMark _ i).comp ⟨D.chart,D.chart.continuous⟩

def tangent (i:Option (Fin (D.n+2))) : C(B.Space,ℂ) :=
  ⟨fun f=>((D.chart f).2 ((finSuccEquiv _).symm i)).val,
     (normFrames_cont _).comp D.chart.continuous⟩

theorem nonzero (i:Option (Fin (D.n+2))) (f:B.Space) : D.tangent i f ≠ 0 :=
  ((D.chart f).2 _).property

def Clean (f:ℂ→B.Space) : Prop :=
  (∀i,MeromorphicAt (fun t=> D.pos i (f t)) 0) ∧
    (∀i,MeromorphicAt (fun t=> D.tangent i (f t)) 0)

theorem separated (f:ℂ→B.Space) : Separated (fun i t=> D.pos i (f t)) :=
  Eventually.of_forall (fun t _ _ h eq=> h ((D.chart (f t)).1.property.1 eq))

end Sites

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids
open Atlas Atlas.PathClasses Geo.Latitude Geo.Petal
open ColoredDisk ColoredDisk.FramedLifts
open Cluster Filter Set Metric Rotate
open scoped Classical Topology unitInterval
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 5700
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5800

namespace Sites

variable {α:Type*} (w:List α) {B:ByLength w.length} (D:Sites B)
  (f:ℂ→B.Space) (A:Gauged (fun i t=>D.pos i (f t)))

def heads (D:Sites B) (f:ℂ→B.Space) : Option (Fin (D.n+2))→ℂ→ℂ :=
  fun i t => D.tangent i (f t)

theorem heads_none (t:ℂ) : heads w D f none t=((D.chart (f t)).2 0).val := by
  simp [heads,tangent]

theorem heads_some (i:Fin (D.n+2)) (t:ℂ) :
    heads w D f (some i) t=((D.chart (f t)).2 i.succ).val := by
  simp [heads,tangent]

theorem slice_read (r:ℝ)
    (h : ∀ u:I,∀ i, let t:ℂ:=(r:ℂ)*(positiveCircle u:ℂ); D.pos i (f t) ≠ A.c ∧ A.mark (some i) t = mobius A.c (D.pos i (f t)))
    {x:B.Space} (b:Path x x)
    (hb:∀u,b u=f ((r:ℂ)*(positiveCircle u:ℂ))) :
    ∃ (y:Ordered w.length) (q:Path y y), (∀u,B.normalize (q u)=b u) ∧
      ExpansionData.Reads w D.idx A.mark (A.moveFrame (heads w D f)) r q := by
  have ok (u:I) (i:Fin (D.n+2)) : A.c ≠ (D.chart (b u)).1.val i := by
    rw [hb]
    exact (h u i).1.symm
  let x' : {a:B.Space//∀i,A.c ≠ (D.chart a).1.val i} :=
    ⟨x,by rw [←b.source]; exact ok 0⟩
  let p : Path x' x' :=
    ⟨⟨fun u=>⟨b u,ok u⟩,b.continuous.subtype_mk _⟩,Subtype.ext b.source,Subtype.ext b.target⟩
  let q:=p.map (D.pick A.c).continuous
  refine ⟨_,q,fun u=>D.retract _ (p u),?_⟩
  intro u i
  let t:ℂ := (r:ℂ)*(positiveCircle u:ℂ)
  have e : (p u).val = f t := hb u
  change ((D.pick A.c (p u)).1).val i = A.mark (D.idx i) t ∧
    ((D.pick A.c (p u)).2 i).val = A.moveFrame (heads w D f) (D.idx i) t
  cases eq:D.idx i with
  | none =>
    have l:=D.fixed _ (p u) i eq
    rw [l.1,l.2,e,A.infinity]
    exact ⟨rfl,(heads_none w D f t).symm⟩
  | some j =>
    have l:=D.move _ (p u) i j eq
    have hj:A.mark (some j) t=mobius A.c (D.pos j (f t)):=(h u j).2
    rw [l.1,l.2,e,hj]
    dsimp only [Gauged.moveFrame]
    rw [hj,heads_some w D f j t]
    exact ⟨rfl,rfl⟩
end Sites

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids
open Atlas Atlas.PathClasses Geo.Latitude Geo.Petal
open ColoredDisk ColoredDisk.FramedLifts
open Cluster Filter Set Metric Rotate
open scoped Classical Topology unitInterval
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 5700
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5800

namespace Sites

variable {α:Type*} (w:List α) {B:ByLength w.length} (D:Sites B) (f:ℂ→B.Space)
  {K V:Type*} [Field K] [AddCommGroup V] [Module K V]
  (θ:α→Kˣ) (ρ:DiskBraids.colored w →* Module.End K V)
  (N:ℕ) (n:0<N) (ph:∀i,θ i ^ N=1) (kill:∀b∈turns w,(ρ b)^N=1)

theorem around_formula {P : ℂ→Prop} (h:∀ᶠt in 𝓝[≠](0:ℂ),P t) :
    ∀ᶠ(r:ℝ) in 𝓝[>] (0:ℝ), ∀u:I, P ((r:ℂ)*(positiveCircle u:ℂ)):=by
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨s,hs,a⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)]
    with r hr hlt
  have hpos : 0<r := hr
  intro u
  apply a (a:=(r:ℂ)*(positiveCircle u:ℂ))
  · simpa [Metric.mem_ball,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos] using!
      (show r<s from hlt)
  · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') (Circle.coe_ne_zero _)

include n ph kill in
theorem small (hf:D.Clean f) :
    ∀ᶠ(r:ℝ) in 𝓝[>] (0:ℝ),∀{x:B.Space} (b:Path x x),
      (∀u,b u=f ((r:ℂ)*(positiveCircle u:ℂ))) →
      ∃ (y:Ordered w.length) (q:Path y y), (∀u,B.normalize (q u)=b u) ∧
      ∀stem:Path (basepoint w) (projectFramed w y),
        SNC.TorsionLift (framedAuto w θ ρ) (atLoop w stem q) := by
  obtain ⟨A,⟨T⟩⟩:=projective_taylor _ hf.1 (D.separated f)
  have ne : ∀ᶠt in 𝓝[≠](0:ℂ),∀i,heads w D f i t ≠0 :=
    Eventually.of_forall (fun _ i=>D.nonzero i _)
  have cc:=T.circles w θ ρ N n ph kill D.idx (A.moveFrame (heads w D f))
    (A.frames_meromorphic _ hf.2) (A.frames_nonzero _ ne)
  filter_upwards [cc,around_formula A.formula] with r c a
  intro x b hb
  obtain ⟨y,q,hq,qr⟩:=slice_read w D f A r a b hb
  exact ⟨y,q,hq,c q qr⟩

end Sites

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
