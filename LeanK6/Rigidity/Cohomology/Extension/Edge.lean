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

public import LeanK6.Rigidity.Cohomology.Atlas.Match
public import LeanK6.Rigidity.PeriodMaps.Obstruction
public import Mathlib.Topology.Connected.LocallyPathConnected
public import LeanK6.Rigidity.PeriodMaps.Rigidity

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
§4.6, lines 824–826. The degree-one edge map in the Čech model. For an arbitrary
cover, a cochain section on an open is written using any ambient extension, with the
identities imposed only on the open.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Edge
open Set Filter Topology Atlas
open scoped Classical
set_option maxHeartbeats 530000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 5200
set_option synthInstance.maxHeartbeats 130000
set_option linter.unusedSectionVars false
variable {X Y K V I J A:Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [Field K] [AddCommGroup V] [Module K V]

structure Cover (Y A:Type*) [TopologicalSpace Y] where
  O:A→Set Y
  op:∀ a, IsOpen (O a)
  fills:∀ y,∃ a,y∈O a

def Cover.pull (U:Cover Y A) (j:C(X,Y)):Cover X A :=
  ⟨fun a=>j ⁻¹' U.O a,fun a=>(U.op a).preimage j.continuous,fun x=>U.fills (j x)⟩

variable (D:Atlas.Charts X (V ≃ₗ[K] V) I) (j:C(X,Y)) (U:Cover Y A)

/-- Locally flat sections, in domain coordinates. On a base open
`W` these are evaluated on `j ⁻¹' W`, i.e. the ordinary direct image. -/
def Flat (O:Set X) (s:X→V):Prop :=
  ∀ i x,x∈O→x∈D.U i→∀ᶠ y in 𝓝 x,D.g i y (s y)=D.g i x (s x)

structure Changes (c:A→A→X→V):Prop where
  flat:∀ a b,Flat D (j ⁻¹' (U.O a ∩ U.O b)) (c a b)
  chain:∀a b d x,j x∈U.O a→j x∈U.O b→j x∈U.O d→
    c a b x + c b d x=c a d x

def Split (c:A→A→X→V):Prop :=
  ∃s:A→X→V,(∀a,Flat D (j ⁻¹' U.O a) (s a)) ∧
    ∀a b x,j x∈U.O a→j x∈U.O b→c a b x=s a x-s b x

theorem Flat.localize {O:Set X} {f g:X→V} (x:X) (hx:x∈O)
    (hg:Flat D O g) (e:∀ᶠ y in 𝓝 x,f y=g y)
    (i:I) (hi:x∈D.U i):∀ᶠ y in 𝓝 x,D.g i y (f y)=D.g i x (f x):=by
  rw [e.self_of_nhds]
  filter_upwards [e,hg i x hx hi] with y v w
  rwa [v]

variable {D j U} {c:A→A→X→V}

/-- Zero after an arbitrary refinement on X already implies zero
on the original cover on Y. No acyclicity assumption on either cover. -/
theorem Changes.inject (z:Changes D j U c) (W:Cover X J) (r:J→A)
    (sub:∀b,W.O b⊆j ⁻¹' U.O (r b))
    (h:Split D (ContinuousMap.id X) W (fun a b=>c (r a) (r b))):
    Split D j U c:=by
  obtain ⟨s,f,w⟩:=h
  choose a ha using W.fills
  let t (b:A) (x:X):=c b (r (a x)) x+s (a x) x
  have glue (b:A)(l:J)(x:X)(hx:j x∈U.O b)(h:x∈W.O l):
      t b x=c b (r l) x+s l x:=by
    have m:=z.chain b (r (a x)) (r l) x hx (sub _ (ha x)) (sub _ h)
    have e:c (r (a x)) (r l) x=s (a x) x-s l x:=w _ _ _ (ha x) h
    rw [e] at m
    unfold t
    rw [←m]
    abel
  refine ⟨t,?_,?_⟩
  · intro b i x hx hi
    have e:=glue b (a x) x hx (ha x)
    rw [e,map_add]
    filter_upwards [((U.op b).preimage j.continuous).mem_nhds hx,
      (W.op (a x)).mem_nhds (ha x),
      z.flat b (r (a x)) i x ⟨hx,sub _ (ha x)⟩ hi,
      f (a x) i x (ha x) hi] with y h k l m
    rw [glue b (a x) y h k,map_add,l,m]
  intro b d x h k
  have w:=z.chain b d (r (a x)) x h k (sub _ (ha x))
  unfold t
  rw [←w]
  abel

theorem Changes.local_zero (z:Changes D j U c) (y:Y):
    ∃O:Set Y,IsOpen O ∧ y∈O ∧ ∃s:A→X→V,
      (∀a,Flat D (j ⁻¹' (U.O a ∩ O)) (s a)) ∧
      ∀a b x,j x∈U.O a→j x∈U.O b→j x∈O→c a b x=s a x-s b x:=by
  obtain ⟨d,h⟩:=U.fills y
  refine ⟨U.O d,U.op d,h,fun a=>c a d,fun a=>z.flat a d,fun a b x p q r=>?_⟩
  exact eq_sub_of_add_eq (z.chain a b d x p q r)

end LeanK6.PeriodMaps.Sphere.LocalSystems.Edge
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Edge
open Set Filter Topology Atlas
open scoped Classical
set_option maxHeartbeats 530000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 5200
set_option synthInstance.maxHeartbeats 130000
set_option linter.unusedSectionVars false
variable {X Y K V I J A:Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [Field K] [AddCommGroup V] [Module K V]
variable {D:Atlas.Charts X (V ≃ₗ[K] V) I} {j:C(X,Y)} {U:Cover Y A}
  {c:A→A→X→V} (z:Changes D j U c)

namespace Changes
def mark (j:C(X,Y)) (U:Cover Y A) (x:X):A:=(U.fills (j x)).choose
theorem marked (x:X):j x∈U.O (mark j U x):=(U.fills (j x)).choose_spec

def chart (D:Atlas.Charts X (V ≃ₗ[K] V) I) (j:C(X,Y)) (U:Cover Y A) (c:A→A→X→V)
    (b:I×A) (x:X) : V ≃ᵃ[K] V :=
  (D.g b.1 x).toAffineEquiv * AffineEquiv.constVAdd K V (c b.2 (mark j U x) x)

theorem formula (b:I×A) (x:X) (v:V):
    chart D j U c b x v=D.g b.1 x (v+c b.2 (mark j U x) x):=by
  rw [add_comm]
  rfl

theorem quotient (z:Changes D j U c) (a b:I×A) (x:X) (h:j x∈U.O a.2)
    (k:j x∈U.O b.2) (v:V):
    (chart D j U c a x * (chart D j U c b x)⁻¹) v =
      (D.g a.1 x * (D.g b.1 x)⁻¹) v + D.g a.1 x (c a.2 b.2 x):=by
  obtain ⟨v,rfl⟩:=(chart D j U c b x).surjective v
  change chart D j U c a x ((chart D j U c b x).symm _) = _
  rw [AffineEquiv.symm_apply_apply,formula,formula]
  change _ = D.g a.1 x ((D.g b.1 x).symm _) + _
  rw [LinearEquiv.symm_apply_apply,←map_add,←z.chain a.2 b.2 _ x h k (marked x)]
  congr 1
  abel

def bundle (z:Changes D j U c): Atlas.Charts X (V ≃ᵃ[K] V) (I×A) where
  U b:=D.U b.1 ∩ j ⁻¹' U.O b.2
  op b:=(D.op b.1).inter ((U.op b.2).preimage j.continuous)
  cov x:=by
    obtain ⟨i,hi⟩:=D.cov x
    exact ⟨(i,mark j U x),hi,marked x⟩
  g:=chart D j U c
  trans a b x h k:=by
    filter_upwards [D.trans a.1 b.1 x h.1 k.1,
      z.flat a.2 b.2 a.1 x ⟨h.2,k.2⟩ h.1,
      ((U.op a.2).preimage j.continuous).mem_nhds h.2,
      ((U.op b.2).preimage j.continuous).mem_nhds k.2] with y e f r s
    apply AffineEquiv.ext
    intro v
    rw [z.quotient a b y r s,z.quotient a b x h.2 k.2,e,f]

def slope (K V:Type*) [Field K] [AddCommGroup V] [Module K V] :
    (V ≃ᵃ[K] V)→*(V ≃ₗ[K] V) where
  toFun e:=e.linear
  map_one':=rfl
  map_mul' _ _:=rfl

theorem push (z:Changes D j U c) {x y:X} (γ:Path x y):
    slope K V (z.bundle.T γ)=D.T γ:=by
  apply Atlas.Charts.Matches.transport
  intro t a b h k
  filter_upwards [γ.continuous.continuousAt.eventually
    (D.trans a.1 b (γ t) h.1 k)] with s m
  change (D.g a.1 (γ t))⁻¹ * D.g a.1 (γ s)=_
  exact D.glue _ _ _ _ m.symm

def algebra (D:Atlas.Charts X (V ≃ₗ[K] V) I) (x:X):
    FundamentalGroup X x →* Module.End K V where
  toFun g:=(D.holonomy x g).toLinearMap
  map_one':=by rw [map_one];rfl
  map_mul' _ _:=by rw [map_mul];rfl

def period (z:Changes D j U c) (x:X):Period K (FundamentalGroup X x) V:=
  Four.affinePeriod (z.bundle.holonomy x)

theorem linear (z:Changes D j U c) (x:X) : (z.period x).T=algebra D x:=by
  apply MonoidHom.ext
  intro g
  obtain ⟨p,rfl⟩:=Atlas.PathClasses.onto g
  change (slope K V ((z.bundle.T p)⁻¹)).toLinearMap=((D.T p)⁻¹).toLinearMap
  rw [map_inv,z.push]

end Changes
end LeanK6.PeriodMaps.Sphere.LocalSystems.Edge
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Edge
open Set Filter Topology Atlas
open scoped Classical
set_option maxHeartbeats 530000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 5200
set_option synthInstance.maxHeartbeats 130000
set_option linter.unusedSectionVars false
variable {X Y K V I J A:Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [Field K] [AddCommGroup V] [Module K V]
variable {D:Atlas.Charts X (V ≃ₗ[K] V) I} {j:C(X,Y)} {U:Cover Y A}
  {c:A→A→X→V} (z:Changes D j U c)

namespace Changes

theorem transport [PathConnectedSpace X] (z:Changes D j U c)
    (o:X) (h:(z.period o).Principal):
    ∃f:X→V,∀{x y:X},∀p:Path x y,z.bundle.T p (f y)=f x:=by
  obtain ⟨v,a⟩:=(z.period o).principal_iff.mp h
  let p : ∀x,Path o x:=fun x=>Classical.choice (PathConnectedSpace.joined o x)
  refine ⟨fun x=>(z.bundle.T (p x)).symm v,fun {x y} q=>?_⟩
  have t:=a (PathClasses.loop (((p x).trans q).trans (p y).symm))
  unfold period at t
  rw [Four.affinePeriod_act,Atlas.Charts.holonomy_loop,z.bundle.read_trans,
    z.bundle.read_trans,z.bundle.read_symm] at t
  have k := congrArg (fun s=>((z.bundle.T (p x)*z.bundle.T q)*(z.bundle.T (p y))⁻¹) s) t.symm
  change ((z.bundle.T (p x)*z.bundle.T q)*(z.bundle.T (p y))⁻¹) v =
    ((z.bundle.T (p x)*z.bundle.T q)*(z.bundle.T (p y))⁻¹)
    (((z.bundle.T (p x)*z.bundle.T q)*(z.bundle.T (p y))⁻¹).symm v) at k
  rw [AffineEquiv.apply_symm_apply] at k
  apply (z.bundle.T (p x)).injective
  rw [AffineEquiv.apply_symm_apply]
  exact k

theorem split [PathConnectedSpace X] [LocallyPathConnectedSpace X] (z:Changes D j U c)
    (o:X) (h:(z.period o).Principal) : Split D j U c:=by
  obtain ⟨f,r⟩:=z.transport o h
  refine ⟨fun a x=>f x+c a (mark j U x) x,?_,?_⟩
  · intro a i x hx hi
    obtain ⟨O,⟨m,s⟩,l⟩:=(path_connected_basis x).mem_iff.mp
      ((z.bundle.op (i,a)).mem_nhds (show x∈z.bundle.U (i,a) from ⟨hi,hx⟩))
    filter_upwards [m] with y hy
    obtain ⟨q,b⟩:=s.joinedIn x (mem_of_mem_nhds m) y hy
    have p:=r q
    rw [z.bundle.in_chart q (i,a) (fun t=>l (b t))] at p
    change (chart D j U c (i,a) x).symm (chart D j U c (i,a) y (f y))=f x at p
    have u:=congrArg (chart D j U c (i,a) x) p
    rw [AffineEquiv.apply_symm_apply,formula,formula] at u
    exact u
  intro a b x h k
  dsimp only
  rw [←z.chain a b _ x h k (marked x)]
  abel

end Changes
end LeanK6.PeriodMaps.Sphere.LocalSystems.Edge
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Edge
open Set Filter Topology Atlas
open scoped Classical
set_option maxHeartbeats 530000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 5200
set_option synthInstance.maxHeartbeats 130000
set_option linter.unusedSectionVars false
variable {X Y K V I J A:Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [Field K] [AddCommGroup V] [Module K V]
variable {D:Atlas.Charts X (V ≃ₗ[K] V) I} {j:C(X,Y)} {U:Cover Y A}
  {c:A→A→X→V} (z:Changes D j U c)

namespace Changes
def origin (j:C(X,Y)) (U:Cover Y A) (c:A→A→X→V) (a:A) (x:X) :=
  -c a (mark j U x) x

theorem value (z:Changes D j U c) (a:A) (i:I×A) (x:X)
    (u:x∈z.bundle.U i) (v:j x∈U.O a):
    z.bundle.g i x (origin j U c a x)= D.g i.1 x (c i.2 a x):=by
  change chart D j U c i x (origin j U c a x)=_
  rw [formula,origin,←z.chain i.2 a _ x u.2 v (marked x)]
  congr 1
  abel

theorem small_step (z:Changes D j U c) (a:A) (p:unitInterval→X) (hp:Continuous p)
    (h:∀t,j (p t)∈U.O a) {l r:unitInterval} {g:V≃ᵃ[K]V}
    (t:z.bundle.Transit p l r g) :
    g (origin j U c a (p r))=origin j U c a (p l):=by
  induction t with
  | @piece i l r le sub =>
    have e:D.g i.1 (p l) (c i.2 a (p l))=D.g i.1 (p r) (c i.2 a (p r)):=by
      refine (isPreconnected_Icc (a:=l) (b:=r)).induction₂
        (fun u v=>D.g i.1 (p u) (c i.2 a (p u))=D.g i.1 (p v) (c i.2 a (p v)))
        ?_ (fun _ _ _ _ _ _=>Eq.trans) (fun _ _ _ _=>Eq.symm)
        (left_mem_Icc.mpr le) (right_mem_Icc.mpr le)
      intro u hu
      have s:=sub u hu
      have f:=(hp.continuousAt (x:=u)).eventually
        (z.flat i.2 a i.1 (p u) ⟨s.2,h u⟩ s.1)
      exact Filter.Eventually.mono (Filter.Eventually.filter_mono nhdsWithin_le_nhds f)
        fun _ z=>z.symm
    change (z.bundle.g i (p l)).symm (z.bundle.g i (p r) _) = _
    rw [z.value a i _ (sub r (right_mem_Icc.mpr le)) (h r),←e,
      ←z.value a i _ (sub l (left_mem_Icc.mpr le)) (h l),AffineEquiv.symm_apply_apply]
  | @join l m r g h _ _ a b =>
    change g (h _) = _
    rw [b,a]

theorem near (z:Changes D j U c) (a:A) {x:X} (γ:Path x x)
    (h:∀t,j (γ t)∈U.O a):
    z.bundle.T γ (origin j U c a x)=origin j U c a x:=by
  simpa only [Path.source,Path.target] using z.small_step a γ γ.continuous h (z.bundle.reads γ)

theorem loop (z:Changes D j U c) (a:A) {o x:X} (q:Path o x) (γ:Path x x)
    (h:∀t,j (γ t)∈U.O a):
    ∃v:V,(z.period o).act (PathClasses.loop ((q.trans γ).trans q.symm)) v=v:=by
  let w:=origin j U c a x
  refine ⟨z.bundle.T q w,?_⟩
  rw [period,Four.affinePeriod_act,Atlas.Charts.holonomy_loop,z.bundle.read_trans,
    z.bundle.read_trans,z.bundle.read_symm]
  let M:=(z.bundle.T q * z.bundle.T γ)*(z.bundle.T q)⁻¹
  change M.symm (z.bundle.T q w) = z.bundle.T q w
  apply M.injective
  rw [AffineEquiv.apply_symm_apply]
  change _ = z.bundle.T q (z.bundle.T γ ((z.bundle.T q).symm (z.bundle.T q w)))
  rw [AffineEquiv.symm_apply_apply,z.near a γ h]

end Changes

/-- Every required peripheral test is realized in arbitrarily small
neighborhoods of one point, up to a positive power and a change of base path. -/
def Seen (j:C(X,Y)) (o:X) (s:Set (FundamentalGroup X o)):Prop:=
  ∀g∈s,∃y:Y,∀O:Set Y,IsOpen O→y∈O→∃(l:ℕ),l≠0∧
    ∃(x:X) (q:Path o x) (γ:Path x x),(∀t,j (γ t)∈O) ∧
      PathClasses.loop ((q.trans γ).trans q.symm)=g^l

theorem Changes.seen (z:Changes D j U c) (o:X)
    (s:Set (FundamentalGroup X o)) (a:Seen j o s):LocalZero (z.period o) s:=by
  intro g h
  obtain ⟨y,m⟩:=a g h
  obtain ⟨b,hb⟩:=U.fills y
  obtain ⟨l,hl,x,q,γ,k,e⟩:=m (U.O b) (U.op b) hb
  obtain ⟨v,vf⟩:=z.loop b q γ k
  rw [e,Period.act] at vf
  refine ⟨l,hl,-v,?_⟩
  rw [map_neg,eq_sub_of_add_eq' vf]
  abel

end LeanK6.PeriodMaps.Sphere.LocalSystems.Edge
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Edge
open Set Filter Topology Atlas
open scoped Classical
set_option maxHeartbeats 530000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 5200
set_option synthInstance.maxHeartbeats 130000
set_option linter.unusedSectionVars false
variable {X Y K V I J A:Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [Field K] [AddCommGroup V] [Module K V]

variable (D:Atlas.Charts X (V ≃ₗ[K] V) I) (j:C(X,Y)) (U:Cover Y A)

def cycles:Submodule K (A→A→X→V) where
  carrier:={c|Changes D j U c}
  zero_mem':=by
    constructor
    · intro a b i x h k
      exact Filter.Eventually.of_forall (fun y=>by change D.g i y 0=D.g i x 0;rw [map_zero,map_zero])
    · intro a b d x h k t
      exact zero_add _
  add_mem':=by
    intro c d h k
    change Changes _ _ _ _ at h k
    constructor
    · intro a b i x e f
      filter_upwards [h.flat a b i x e f,k.flat a b i x e f] with y u v
      simp only [Pi.add_apply,map_add,u,v]
    intro a b g x e f m
    simp only [Pi.add_apply,←h.chain a b g x e f m,←k.chain a b g x e f m]
    abel
  smul_mem':=by
    intro u c h
    change Changes _ _ _ _ at h
    constructor
    · intro a b i x e f
      filter_upwards [h.flat a b i x e f] with y v
      simp only [Pi.smul_apply,map_smul,v]
    intro a b g x e f m
    simp only [Pi.smul_apply,←smul_add,h.chain a b g x e f m]

def differences:Submodule K (cycles D j U) where
  carrier:={c|Split D j U c.val}
  zero_mem':=by
    refine ⟨fun _ _=>0,fun a i x e f=>Filter.Eventually.of_forall (fun _=>?_),?_⟩
    · simp
    · intro a b x h k
      exact (sub_zero (0:V)).symm
  add_mem':=by
    rintro c d ⟨s,f,g⟩ ⟨t,m,n⟩
    refine ⟨fun a x=>s a x+t a x,?_,?_⟩
    · intro a i x e k
      filter_upwards [f a i x e k,m a i x e k] with y u v
      rw [map_add,u,v,map_add]
    intro a b x e k
    change c.val a b x + d.val a b x=_
    rw [g a b x e k,n a b x e k]
    exact sub_add_sub_comm _ _ _ _
  smul_mem':=by
    rintro u c ⟨s,f,g⟩
    refine ⟨fun a x=>u • s a x,?_,?_⟩
    · intro a i x e k
      filter_upwards [f a i x e k] with y v
      rw [map_smul,v,map_smul]
    intro a b x e k
    change u • c.val a b x=_
    rw [g a b x e k,smul_sub]

abbrev H1 := (cycles D j U) ⧸ differences D j U

theorem vanishes_iff :
    Subsingleton (H1 D j U) ↔ ∀ c,Changes D j U c→Split D j U c:=by
  constructor
  · intro h c z
    exact (Submodule.Quotient.mk_eq_zero (differences D j U)).mp
      (@Subsingleton.elim _ h (Submodule.Quotient.mk ⟨c,z⟩) 0)
  intro h
  have zero:∀a:H1 D j U,a=0:=by
    intro a
    obtain ⟨b,rfl⟩:=Submodule.Quotient.mk_surjective _ a
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h b.val b.property)
  exact ⟨fun a b=>(zero a).trans (zero b).symm⟩

/-- All covers, hence no condition on the choice of Čech representative. -/
theorem vanishing [PathConnectedSpace X] [LocallyPathConnectedSpace X] [CharZero K] (o:X)
    (s:Set (FundamentalGroup X o)) (a:Seen j o s) (r:ℕ)
    (N:Subgroup (FundamentalGroup X o)) [N.Normal]
    (rels:N≤Subgroup.normalClosure ((fun t=>t^r) '' s))
    (ord:∀t∈s,t^r∈N) {E:Type*} [AddCommGroup E] [Module K E]
    (ρ:(FundamentalGroup X o ⧸ N)→*Module.End K E) (rigid:Rigid ρ)
    (inc:Summand (Changes.algebra D o) (ρ.comp (QuotientGroup.mk' N))) :
    Subsingleton (H1 D j U):=by
  apply (vanishes_iff D j U).mpr
  intro c z
  refine z.split o (principal_of_local s r N rels ord ρ rigid _ ?_ (z.seen o s a))
  rw [z.linear o]
  exact inc

end LeanK6.PeriodMaps.Sphere.LocalSystems.Edge
end
