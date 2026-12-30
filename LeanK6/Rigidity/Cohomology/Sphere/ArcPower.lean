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

public import LeanK6.Rigidity.Cohomology.Sphere.Representation
public import LeanK6.Rigidity.Cohomology.Sphere.Sites
public import LeanK6.Rigidity.Cohomology.Sphere.SLCurve
public import LeanK6.Rigidity.Cohomology.Sphere.DiskLift
public import LeanK6.Rigidity.Cohomology.Sphere.OrbitGerm
public import LeanK6.Rigidity.Cohomology.Sphere.RadialPower

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open Set Atlas Atlas.PathClasses CategoryTheory Cluster.ExpansionData

variable {G H A:Type*} [Group G] [Group H] [Group A]
  {ρ:G→*A} {τ:H→*A} {x:G}

theorem TorsionLift.send (h:TorsionLift ρ x) (f:G→*H)
    (a:∀g,IsOfFinOrder (ρ g) → IsOfFinOrder (τ (f g))) : TorsionLift τ (f x):=by
  obtain ⟨s,m,fs,hm,com,ord,mem⟩:=h
  have hs : Subgroup.closure s ≤ (Subgroup.closure (f '' s)).comap f :=
    (Subgroup.closure_le _).mpr fun g hg => Subgroup.subset_closure (mem_image_of_mem _ hg)
  refine ⟨f '' s,m,fs.image f,hm,?_,?_,?_⟩
  · rintro _ ⟨b,hb,rfl⟩ _ ⟨c,hc,rfl⟩
    exact (com b hb c hc).map f
  · rintro _ ⟨b,hb,rfl⟩
    exact a b (ord b hb)
  · rw [←map_pow]
    exact hs mem

theorem TorsionLift.root {n:ℕ} (h:TorsionLift ρ (x^n)) (hn:0<n) : TorsionLift ρ x:=by
  obtain ⟨s,m,fs,hm,com,ord,mem⟩:=h
  exact ⟨s,n*m,fs,mul_ne_zero hn.ne' hm,com,ord,by rwa [pow_mul]⟩

theorem TorsionLift.conj (h:TorsionLift ρ x) (g:G) :
    TorsionLift ρ (g*x*g⁻¹):=by
  apply h.send (MulAut.conj g).toMonoidHom
  intro b hb
  change IsOfFinOrder (ρ (g*b*g⁻¹))
  rw [map_mul,map_mul,map_inv]
  obtain ⟨n,hn,e⟩:=hb.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,
    by rw [conj_pow,e,mul_one,mul_inv_cancel]⟩

variable {X:Type*} [TopologicalSpace X] {o y:X} {R:FundamentalGroup X o→*A}

theorem TorsionLift.byPath (p q:Path o y) (a:Path y y)
    (h:TorsionLift R (PointCollisions.around p a)) : TorsionLift R (PointCollisions.around q a):=by
  let c:FundamentalGroup X o:= PathClasses.loop (q.trans p.symm)
  have e : c⁻¹*PointCollisions.around p a*c=PointCollisions.around q a:=by
    rw [←Cluster.ExpansionData.conjugate_loop,←Cluster.ExpansionData.conjugate_loop]
    unfold c
    rw [← PathClasses.symm,Path.trans_symm,Path.symm_symm]
    apply CategoryTheory.End.ext
    change (((slide q).hom ≫ (slide p).inv) ≫ (((slide p).hom ≫ (loop a).asHom ≫ (slide p).inv) ≫
        ((slide p).hom ≫ (slide q).inv))) =
      ((slide q).hom ≫ (loop a).asHom ≫ (slide q).inv)
    simp only [Category.assoc,Iso.inv_hom_id_assoc]
  have k:=h.conj c⁻¹
  rwa [inv_inv,e] at k

end LeanK6.PeriodMaps.Sphere.Geo.SNC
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

variable {α:Type*} (p:List α) (h:3≤p.length) (y:Special.SL (Fin p.length))

theorem push_around_sphere {x:Ordered p.length} {a:Special.SL (Fin p.length)}
    (q:Path x x) (v:Path a a)
    (s:Path (Special.affineSource p) x) (t:Path y a) :
    let u:=(byLength p.length h).normalize
    let j:=sphereProject p h
    framedSpherePush p h y (atLoop p (s.map (deck p).cont) q) =
      PointCollisions.around (((s.map u.continuous).prod t).map j.continuous)
        (((q.map u.continuous).prod v).map j.continuous):=by
  let u:=(byLength p.length h).normalize
  let j:=sphereProject p h
  change framedSpherePush p h y (loop (((s.map (deck p).cont).trans
      (q.map (deck p).cont)).trans (s.map (deck p).cont).symm)) =
    loop (((((s.map u.continuous).prod t).map j.continuous).trans
      (((q.map u.continuous).prod v).map j.continuous)).trans
      (((s.map u.continuous).prod t).map j.continuous).symm)
  have l : ((s.map (deck p).cont).trans (q.map (deck p).cont)).trans
      (s.map (deck p).cont).symm =
      ((s.trans q).trans s.symm).map (deck p).cont := by
    rw [Path.map_trans,Path.map_trans];rfl
  rw [l,framedSpherePush_loop p h y _ ((t.trans v).trans t.symm)]
  change loop (((((s.trans q).trans s.symm).map u.continuous).prod
    ((t.trans v).trans t.symm)).map j.continuous)=_
  rw [Path.map_trans,Path.map_trans,←Path.trans_prod_eq_prod_trans,
    ←Path.trans_prod_eq_prod_trans,Path.map_trans,Path.map_trans]
  rfl

variable {K V:Type*} [Field K] [AddCommGroup V] [Module K V]
  (θ:α→Kˣ) (ρ:DiskBraids.colored p →* Module.End K V)
  (R:FundamentalGroup (SphereSpace p h) (sphereBase p h y)→*(V≃ₗ[K]V))
  (push:∀g,R (framedSpherePush p h y g)=framedAuto p θ ρ g)

include push in
theorem projected {x:Ordered p.length} {a:Special.SL (Fin p.length)}
    (q:Path x x) (v:Path a a)
    (b:∀stem:Path (basepoint p) (projectFramed p x),SNC.TorsionLift (framedAuto p θ ρ)
       (atLoop p stem q))
    {u:SphereSpace p h} (z:Path u u)
    (eq:∀t,z t=sphereProject p h ((byLength p.length h).normalize (q t),v t))
    (stem:Path (sphereBase p h y) u) :
    SNC.TorsionLift R (PointCollisions.around stem z):=by
  letI:=ordered_path p.length
  letI:=Special.option_simply_connected (Fin p.length)
  obtain ⟨s⟩:=PathConnectedSpace.joined (Special.affineSource p) x
  obtain ⟨t⟩:=PathConnectedSpace.joined y a
  have v₁:=b (s.map (deck p).cont)
  have v₂:=v₁.send (τ:=R) (framedSpherePush p h y) (fun g hg=> by rwa [push])
  rw [push_around_sphere p h y q v s t] at v₂
  obtain ⟨c,ec⟩:=ExpansionData.replace_loop stem z
    (((q.map (byLength p.length h).normalize.continuous).prod v).map (sphereProject p h).continuous) eq
  rw [ec]
  exact SNC.TorsionLift.byPath _ c _ v₂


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

open LeanK6.OrbitCoefficientGerms
abbrev MarksAt := (byLength p.length h).Space
abbrev TopSheet := MarksAt p h × Special.SL (Fin p.length)

def extendHole (t:ℂ):Hole := if a:t∈window true then ⟨t,a⟩ else half

theorem extend_val (t:Hole) : extendHole t.val=t:=by
  rw [extendHole,dite_eq_left t.property]

theorem extend_near : ∀ᶠ t in 𝓝[≠] (0:ℂ), (extendHole t).val=t:=by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0:ℂ) one_pos)] with t ne lt
  have e:t∈window true:=⟨by simpa [Metric.mem_ball] using! lt,fun _=> ne⟩
  rw [extendHole,dite_eq_left e]

abbrev CoverArc := C(Hole,SphereSpace p h)
abbrev UpArc := C(Hole,TopSheet p h)

theorem lift_arc (f:CoverArc p h) :
    ∃ (r:ℕ) (hr:0<r),letI : NeZero r := ⟨hr.ne'⟩
      ∃ g:UpArc p h,∀t,sphereProject p h (g t)=f (power r true t) := by
  let d:=Special.sphereDeck (young p.get) (lengthAction p h)
  apply finite_boundary_lift (Special.project_covering (young p.get) (lengthAction p h)) d.onto _ f
  intro b
  obtain ⟨a,rfl⟩:=d.onto b
  let u:young p.get → {t:TopSheet p h//sphereProject p h t=sphereProject p h a}:=
    fun i=>⟨d.move i a,d.move_eq i a⟩
  apply Finite.of_surjective u
  rintro ⟨t,ht⟩
  obtain ⟨i,hi⟩:=(d.orbit a t).mp ht.symm
  exact ⟨i,Subtype.ext hi⟩

variable (f:CoverArc p h)

def Controlled (c:C(MarksAt p h,ℂ)):Prop:=
  (∀i,MeromorphicAt (fun t=>orbitCoeff (young p.get) (lengthAction p h) c i
      (f (extendHole t))) 0) ∧
  ∀(r:ℕ) [NeZero r] (g:UpArc p h), (∀t,sphereProject p h (g t)=f (power r true t)) →
    ∀ᶠ t in 𝓝[≠] (0:ℂ),AnalyticAt ℂ (fun z=>c (g (extendHole z)).1) t

def ArcInput : Prop :=
  (∀i,Controlled p h f ((sites p.length h).pos i)) ∧
    (∀i,Controlled p h f ((sites p.length h).tangent i))

theorem Controlled.mer {c:C(MarksAt p h,ℂ)} (a:Controlled p h f c)
    (r:ℕ) [NeZero r] (g:UpArc p h)
    (l:∀t,sphereProject p h (g t)=f (power r true t)) :
    MeromorphicAt (fun z=>c (g (extendHole z)).1) 0:=by
  apply meromorphicAt_of_punctured_lift (young p.get) (lengthAction p h) c
    (fun t=>f (extendHole t)) (fun t=>(g (extendHole t)).1) (fun t=>(g (extendHole t)).2)
    (NeZero.pos r) _ a.1 (a.2 r g l)
  filter_upwards [extend_near] with t ht
  apply (l (extendHole t)).trans
  apply congrArg f
  rw [←ht,show (extendHole (extendHole t).val)=_ from extend_val _]
  exact (extend_val (power r true (extendHole t))).symm

theorem ArcInput.clean (a:ArcInput p h f)
    (r:ℕ) [NeZero r] (g:UpArc p h)
    (l:∀t,sphereProject p h (g t)=f (power r true t)) :
    (sites p.length h).Clean (fun t=>(g (extendHole t)).1):=
  ⟨fun i=>Controlled.mer _ _ _ (a.1 i) r g l,fun i=>Controlled.mer _ _ _ (a.2 i) r g l⟩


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


include n ph kill idn in
theorem cover_step (a:ArcInput p h f) (r:ℕ) [NeZero r] (g:UpArc p h)
    (l:∀t,sphereProject p h (g t)=f (power r true t)) :
    ∀ᶠ (δ:ℝ) in 𝓝[>] (0:ℝ), ∀{b:Hole} (q:Path b b),
      (∀ t,(q t).val=(δ:ℂ)*(positiveCircle t:ℂ)) →
      ∀s:Path (sphereBase p h y) (f (power r true b)),
        TorsionLift R (PointCollisions.around s ((q.map (power_continuous r true)).map f.continuous)):=by
  have c:=Sites.small p (sites p.length h) (fun t=>(g (extendHole t)).1)
    θ ρ N n ph kill (ArcInput.clean p h f a r g l)
  filter_upwards [c] with δ u
  intro b q pos s
  let z:=q.map (continuous_fst.comp g.continuous)
  let v:=q.map (continuous_snd.comp g.continuous)
  have e (t:I) : z t = (g (extendHole ((δ:ℂ)*(positiveCircle t:ℂ)))).1 := by
    rw [←pos,extend_val];rfl
  obtain ⟨x,d,hx,hd⟩:=u z e
  apply projected p h y θ ρ R idn d v hd _ _ s
  intro t
  rw [hx]
  exact (l (q t)).symm

theorem stem_power {X Z:Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {o:Z} {a b:X} (j:C(X,Z)) (s:Path o (j a)) (t:Path a b)
    (u:Path a a) (v:Path b b) (m:ℕ) (e:PointCollisions.around t v=(loop u)^m) :
    PointCollisions.around (s.trans (t.map j.continuous)) (v.map j.continuous) =
      (PointCollisions.around s (u.map j.continuous))^m:=by
  have eq:=congrArg (push j.continuous a) e
  rw [FramedLifts.push_around,map_pow,push_loop] at eq
  rw [ExpansionData.stem_stem,← ExpansionData.conjugate_loop,← ExpansionData.conjugate_loop]
  change ExpansionData.conjugate s (PointCollisions.around (t.map j.continuous) (v.map j.continuous))=_
  rw [eq,map_pow]

def PositiveLifts : Prop :=
  ∀(m:ℕ) [NeZero m] (δ:ℝ),0<δ→δ<1→
    ∃(b:Hole) (q:Path b b), (∀t,(q t).val=(δ:ℂ)*(positiveCircle t:ℂ)) ∧
    ∃t:Path SNC.half (power m true b), PointCollisions.around t (q.map (power_continuous m true)) =
      (loop (circle half))^m

theorem positive_lifts : PositiveLifts:=by
  intro m h δ hd h1
  obtain ⟨b,q,_,p,t,e⟩:=SNC.radial_power m δ hd h1
  exact ⟨b,q,p,t,e⟩

include n ph kill idn in
theorem arc_power (a:ArcInput p h f)
    (s:Path (sphereBase p h y) (f half)) :
    TorsionLift R (PointCollisions.around s ((circle half).map f.continuous)) := by
  obtain ⟨m,hm,g,l⟩:=lift_arc p h f
  letI : NeZero m := ⟨hm.ne'⟩
  have c:=cover_step p h y θ ρ R idn N n ph kill f a m g l
  obtain ⟨δ,d,u,v⟩:=(c.and ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos))))).exists
  obtain ⟨b,q,eq,t,e⟩:=positive_lifts m δ u v
  apply TorsionLift.root (n:=m) _ hm
  rw [←stem_power f s t (circle half) (q.map (power_continuous m true)) m e]
  exact d q eq _

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
