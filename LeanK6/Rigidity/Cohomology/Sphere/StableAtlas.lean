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

public import LeanK6.Rigidity.Cohomology.Sphere.Transversals
public import LeanK6.Rigidity.BoundaryArcs.BranchPower
public import LeanK6.Rigidity.MotionOfMarks.MotionMonodromy
public import LeanK6.Rigidity.Cohomology.Sphere.Controlled
public import LeanK6.Rigidity.Cohomology.Sphere.FiberCohomology

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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

open SNC

open scoped OnePoint

namespace StableWitness
variable {α:Type*} (w:List α) {B:ByLength w.length} (D:Sites B) (F:ℂ→B.Space)
  {K V:Type*} [Field K] [AddCommGroup V] [Module K V]
  (θ:α→Kˣ) (ρ:DiskBraids.colored w →* Module.End K V)

def Charts : Prop :=
  ∃ (A:Gauged (fun i t=>D.pos i (F t))) (S:ExpansionData A.mark)
    (L:Mark.FrameLaurent (A.moveFrame (Sites.heads w D F)))
    (M:S.StableLimit (Sites.gauge_anchors D F A S) L) (U:S.StableSections),
      Gluing S ∧ (∃ N:ℕ, 0<N ∧ (∀i,θ i ^ N=1) ∧ ∀b∈turns w,(ρ b)^N=1) ∧
      ∀ᶠ (r:ℝ) in 𝓝[>] (0:ℝ), r<M.radius ∧
        ∀{x:B.Space} (b:Path x x), (∀u,b u=F ((r:ℂ)*(positiveCircle u:ℂ))) →
          ∃(x':Ordered w.length) (q:Path x' x'),
            (∀u,B.normalize (q u)=b u) ∧
            U.Traces (Sites.gauge_anchors D F A S) w D.idx (A.moveFrame (Sites.heads w D F)) r q

theorem prepared (N:ℕ) (n:0<N) (ph:∀i,θ i ^ N=1) (kill:∀b∈turns w,(ρ b)^N=1)
    (clean:D.Clean F) : Charts w D F θ ρ:=by
  obtain ⟨A,S,L,a⟩:=Sites.gauge_prepared D F clean
  have gl:=glued S a
  obtain ⟨M⟩:=S.stableLimit (Sites.gauge_anchors D F A S) L
  obtain ⟨U⟩:=ExpansionData.stable_sections gl
  refine ⟨A,S,L,M,U,gl,⟨N,n,ph,kill⟩,?_⟩
  filter_upwards [Sites.around_formula A.formula,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds M.positive),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds U.pos)] with r c hr lt d
  refine ⟨lt,?_⟩
  intro x b hb
  obtain ⟨y,q,u,h⟩:=Sites.slice_read w D F A r c b hb
  exact ⟨y,q,u,U.traces _ w D.idx _ q hr d h⟩

end StableWitness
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

open SNC
variable {α:Type*} (p:List α) (h:3≤p.length) (y:Special.SL (Fin p.length))


variable {K V:Type*} [Field K] [AddCommGroup V] [Module K V]
  (θ:α→Kˣ) (ρ:DiskBraids.colored p →* Module.End K V)
  (R:FundamentalGroup (SphereSpace p h) (sphereBase p h y)→*(V≃ₗ[K]V))
  (idn:∀g,R (framedSpherePush p h y g)=framedAuto p θ ρ g)
  (N:ℕ) (n:0<N) (ph:∀i,θ i ^ N=1) (kill:∀b∈turns p,(ρ b)^N=1)
  (f:CoverArc p h)



def LimitOver : Prop :=
  ∃ m:ℕ,∃ hf:(BaseChange.pullback m).Finite,
    ∃g:UpArc p h, (∀t,sphereProject p h (g t)=f (BaseChange.map m hf true t)) ∧
     StableWitness.Charts p (sites p.length h) (fun t=>(g (extendHole t)).1) θ ρ

include n ph kill in
theorem LimitOver.of_arc (a:ArcInput p h f):LimitOver p h θ ρ f:=by
  obtain ⟨m,hf,g,l⟩:=BaseChange.lift p h f
  let : NeZero m := ⟨(BaseChange.positive hf).ne'⟩
  exact ⟨m,hf,g,l,StableWitness.prepared _ _ _ _ _ N n ph kill
    (ArcInput.clean p h f a m g (BaseChange.over p h f l))⟩

include idn in
theorem cover_stable (r:ℕ) [NeZero r] (g:UpArc p h)
    (l:∀t,sphereProject p h (g t)=f (power r true t))
    (a:StableWitness.Charts p (sites p.length h) (fun t=>(g (extendHole t)).1) θ ρ) :
    ∀ᶠ (δ:ℝ) in 𝓝[>] (0:ℝ), ∀{b:Hole} (q:Path b b),
      (∀ t,(q t).val=(δ:ℂ)*(positiveCircle t:ℂ)) →
      ∀s:Path (sphereBase p h y) (f (power r true b)),
        TorsionLift R (PointCollisions.around s ((q.map (power_continuous r true)).map f.continuous)):=by
  obtain ⟨A,T,L,M,U,gl,⟨N,n,ph,kill⟩,c⟩:=a
  have mon:=M.finite_monodromy gl U p (sites p.length h).idx θ ρ N n ph kill
  filter_upwards [c,mon] with δ u dmon
  intro b q pos s
  let z:=q.map (continuous_fst.comp g.continuous)
  let v:=q.map (continuous_snd.comp g.continuous)
  have e (t:I) : z t = (g (extendHole ((δ:ℂ)*(positiveCircle t:ℂ)))).1 := by
    rw [←pos,extend_val];rfl
  obtain ⟨x,d,hx,reads⟩:=u.2 z e
  apply projected p h y θ ρ R idn d v (dmon d reads) _ _ s
  intro t
  rw [hx]
  exact (l (q t)).symm


include idn in
theorem LimitOver.finite (a:LimitOver p h θ ρ f)
    (s:Path (sphereBase p h y) (f half)) :
    TorsionLift R (PointCollisions.around s ((circle half).map f.continuous)) := by
  obtain ⟨m,hf,g,l,c₀⟩:=a
  have hm := BaseChange.positive hf
  let : NeZero m := ⟨hm.ne'⟩
  have c:=cover_stable p h y θ ρ R idn f m g (BaseChange.over p h f l) c₀
  obtain ⟨δ,d,u,v⟩:=(c.and ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos))))).exists
  obtain ⟨b,q,eq,t,e⟩:=positive_lifts m δ u v
  apply TorsionLift.root (n:=m) _ hm
  rw [←stem_power f s t (circle half) (q.map (power_continuous m true)) m e]
  exact d q eq _

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids
open ColoredDisk ColoredDisk.FramedLifts
open Constituent
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 6200

open RibbonOperators LeanK6.GroundField Atlas LocalSystems.Edge

open SNC Geo.Latitude
variable {k J : Type*} [Field k] [CharZero k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[k] SplitAlg k d) (T : Crossing k J)
  (hs : Function.Involutive (HopfAlgebra.antipode k (A:=J)))
  (p : List (Fin n)) (h : 3 ≤ p.length)
  (y : Special.SL (Fin p.length))



theorem around_stable {r:ℕ} (hr:0<r) (a:T.curl^r=1)
    {M:Type} [Fintype M] [DecidableEq M] {F:Type*} [TopologicalSpace F]
    (z:F) (f:C(Poly M true × F,SphereSpace p h))
    (s:Path (sphereBase p h y) (f (SNC.middle M,z))) (i:M)
    (mer:ArcInput p h (f.comp (pin z i))) :
    TorsionLift (sphereRibbonAction e T hs p h y) (externalMeridian M z f s i) := by
  change TorsionLift _ (PointCollisions.around s ((tangentMeridian M z i).map f.continuous))
  rw [move_base s ((tangentMeridian M z i).map f.continuous) ((circle SNC.half).map (f.comp (pin z i)).continuous)
    (congrArg f (pin_half z i)) (fun t=>congrArg f (pin_circle z i t))]
  refine LimitOver.finite p h y (curlUnit e T hs) (RibbonOperators.artinAction e T p)
    (sphereRibbonAction e T hs p h y) (sphereRibbonAction_push e T hs p h y) _ ?_ _
  exact LimitOver.of_arc _ _ _ _ r hr (curlUnit_power e T hs a) (RibbonOperators.artinAction_pow e T hs a p) _ mer

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end


noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids
open ColoredDisk ColoredDisk.FramedLifts
open Constituent
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 6200

open RibbonOperators LeanK6.GroundField Atlas LocalSystems.Edge

open SNC
variable {α:Type*} (p:List α) (h:3≤p.length) {Y:Type*} [TopologicalSpace Y]
  {m:ℕ} {j:C(SphereSpace p h,Y)} (A:Boundary j m)

def RegularPins : Prop :=
  ∃ S:Finset (Algebraic.invariantRing p h), Algebra.adjoin ℂ (S:Set (Algebraic.invariantRing p h)) = ⊤ ∧
   ∀y,letI:Nonempty (Fin (A.count y)):=Fin.pos_iff_nonempty.mp (A.pos y)
     ∀i:Fin (A.count y),∀b∈S,∃num den:ℂ→ℂ,
       AnalyticAt ℂ num 0 ∧ AnalyticAt ℂ den 0 ∧
       (∀t:Hole,AnalyticAt ℂ num t.val ∧ AnalyticAt ℂ den t.val ∧ den t.val≠0) ∧
       ∀t:Hole,Algebraic.seen p h ((A.patch y).part.comp (pin 0 i)) b t.val=num t.val/den t.val

theorem RegularPins.transverse (g:RegularPins p h A) : Transverse p h A:=by
  obtain ⟨S,s,a⟩:=g
  intro y
  letI:Nonempty (Fin (A.count y)):=Fin.pos_iff_nonempty.mp (A.pos y)
  intro i
  refine Algebraic.invariant_arcInput_generators p h _ S s (fun b hb=>?_)
  obtain ⟨u,v,a,c,d,e⟩:=a y i b hb
  exact Algebraic.goodGerm_of_ratio _ _ _ _ _ _ a c d e
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end


noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids
open ColoredDisk ColoredDisk.FramedLifts
open Constituent
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 6200

open RibbonOperators LeanK6.GroundField Atlas LocalSystems.Edge

open SNC
variable {Y:Type*} [TopologicalSpace Y]
variable {J:Type*} [Ring J] [HopfAlgebra ℂ J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A:=J)))
  (p : List (Fin n)) (h : 3 ≤ p.length)
  (y : Special.SL (Fin p.length))


variable {W L:Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]
  {m:ℕ} {j:C(SphereSpace p h,Y)} (A:Boundary j m)

theorem Transverse.on_stable_piece (a:Transverse p h A) {r:ℕ} (hr:0<r) (pw:T.curl^r=1)
    (B:Atlas.Charts (SphereSpace p h) (W ≃ₗ[ℂ] W) L)
    (t:W→ₗ[ℂ]invSpace (word e p).act) (inj:Function.Injective t)
    (eq:∀g x,t (B.holonomy (sphereBase p h y) g x) = sphereRibbonAction e T hs p h y g (t x)) :
    A.Marked (sphereBase p h y) B := by
  letI := spherePath p h
  intro b
  letI : Nonempty (Fin (A.count b)):=Fin.pos_iff_nonempty.mp (A.pos b)
  let s := PathConnectedSpace.somePath (sphereBase p h y) ((A.patch b).part (SNC.middle _,0))
  refine ⟨s,fun i=>?_⟩
  have c := around_stable e T hs p h y hr pw 0 (A.patch b).part s i (a b i)
  obtain ⟨u,n,fin,pos,com,ord,mem⟩:=c
  exact ⟨u,n,fin,pos,com,fun g hg=>finite_piece _ _ t inj eq g (ord g hg),mem⟩

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids
open ColoredDisk ColoredDisk.FramedLifts
open Constituent
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 6200

open RibbonOperators LeanK6.GroundField Atlas LocalSystems.Edge

open SNC
variable {J:Type*} [Ring J] [HopfAlgebra ℂ J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A:=J)))
  (p : List (Fin n)) (h : 3 ≤ p.length)
  (y : Special.SL (Fin p.length))



variable (b:Piece e T hs p h y)
variable {r:ℕ} [NeZero r] (hr:T.curl^r=1)
  {Y:Type*} [TopologicalSpace Y] {m:ℕ} {j:C(SphereSpace p h,Y)}
  (A:Boundary j m) (I:Transverse p h A)
  (seen:Seen j (sphereBase p h y) (aroundSet p (framedSpherePush p h y)))
  (ordered:OrderedSemisimple e T p)
  (rigid:Rigid (doubled p r (rootedAction e T hs hr p)))
  (B:PieceCharts e T hs p h y b)
  (rep:Changes.algebra B (sphereBase p h y) = b.act)

include hr I rep in
theorem stable_marked : A.Marked (sphereBase p h y) B:=by
  apply Transverse.on_stable_piece e T hs p h y A I (NeZero.pos r) hr B b.W.subtype
    (Submodule.subtype_injective _)
  intro g x
  exact congrArg (fun t:↥b.W=>t.val) (LinearMap.congr_fun (DFunLike.congr_fun rep g) x)


include hr I rep seen ordered rigid in
theorem stable_edge {L:Type*} (U:Cover Y L):
    MiddleAndZero A B U:=by
  letI:=sphereLocPath p h
  letI:=spherePath p h
  refine A.edge _ B (stable_marked e T hs p h y b hr A I B rep) _ seen r
    (relations p r (framedSpherePush p h y)) le_rfl (fun t a=>OrderedPowers.relation _ _ a)
    (doubledX (quotientLinear e T hs p h y hr)) (sphere_rigid e T hs p h y hr rigid) ?_ U
  rw [rep]
  exact sphere_piece e T hs p h y hr ordered b

include hr seen ordered rigid in
theorem stable_atlas (reg:RegularPins p h A) :
    ∃D:PieceCharts e T hs p h y b,
      Changes.algebra D (sphereBase p h y)=b.act ∧
      A.Marked (sphereBase p h y) D ∧
      ∀U:Cover Y Y,MiddleAndZero A D U:=by
  obtain ⟨D,l⟩:=piece_system e T hs p h y b
  have t:=reg.transverse
  exact ⟨D,l,stable_marked e T hs p h y b hr A t D l,
    stable_edge e T hs p h y b hr A t seen ordered rigid D l⟩

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
