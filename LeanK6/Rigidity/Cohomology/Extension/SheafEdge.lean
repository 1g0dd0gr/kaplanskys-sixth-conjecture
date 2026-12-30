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

public import LeanK6.Rigidity.Cohomology.Extension.Intersection
public import LeanK6.Rigidity.Cohomology.Extension.Sections

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open LocalCochains Filter Metric Topology Set
open scoped Classical
set_option maxHeartbeats 950000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 165000
set_option linter.unusedSectionVars false
variable {X Y Z V I:Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [AddCommGroup V] [Module ℂ V]

section
variable (D:Atlas.Charts X (V ≃ₗ[ℂ] V) I)

def precompose (f:C(Z,X)) (O:Set X) (U:Set Z) (h:MapsTo f U O):
    ↥(sections D O)→ₗ[ℂ] ↥(sections (D.pullback f) U) where
  toFun s:=⟨fun t=>s.val ⟨_,h t.property⟩,by
    obtain ⟨p,e,m⟩:=s.property
    exact ⟨p ∘ f,fun i x a b=>f.continuous.continuousAt.eventually (e i (f x) (h a) b),
      fun t=>m _⟩⟩
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

theorem chart_bijective (f:C(Z,X)) (emb:IsOpenEmbedding f) (O:Set X) (U:Set Z)
    (h:MapsTo f U O) (onto:O⊆f '' U):Function.Bijective (precompose D f O U h):=by
  constructor
  · intro g k eq
    apply Subtype.ext
    funext z
    obtain ⟨x,hx,u⟩:=onto z.property
    have e:(⟨f x,h hx⟩:O)=z:=Subtype.ext u
    rw [←e]
    exact congrArg (fun s=>s.val ⟨x,hx⟩) eq
  intro a
  obtain ⟨p,e,m⟩:=a.property
  let g:X→V:=Function.extend f p (fun _=>0)
  have q (z:Z):g (f z)=p z:=emb.injective.extend_apply p _ z
  have fl:LocalSystems.Edge.Flat D O g:=by
    intro i z hz hi
    obtain ⟨x,hx,rfl⟩:=onto hz
    rw [←emb.map_nhds_eq]
    change ∀ᶠ y in 𝓝 x,D.g i (f y) (g (f y))=D.g i (f x) (g (f x))
    filter_upwards [e i x hx hi] with y h'
    rw [q,q]
    exact h'
  refine ⟨⟨fun z=>g z.val,g,fl,fun _=>rfl⟩,?_⟩
  apply Subtype.ext
  funext z
  exact (q z.val).trans (m z).symm
end

variable (J:Type) [Fintype J] [Nonempty J]
  (F:Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (j:C(X,Y))

structure Patch where
  whole : C(Poly J false × F,Y)
  part : C(Poly J true × F,X)
  full : IsOpenEmbedding whole
  restrict : IsOpenEmbedding part
  square : ∀z,whole (tangentForget J z)=j (part z)
  precise : ∀z,whole z∈Set.range j → z∈Set.range (tangentForget J (Z:=F))

namespace Patch
variable {J F j} (P:Patch J F j) (inj:Function.Injective j)
  (D:Atlas.Charts X (V≃ₗ[ℂ]V) I) (O:Set (Poly J false × F))

def pull :
    ↥(sections D (j ⁻¹' (P.whole '' O))) →ₗ[ℂ] ↥(directSpace J F (D.pullback P.part) O):=
  precompose D P.part _ _ (fun z hz=>⟨tangentForget J z,hz,P.square z⟩)

include inj in
theorem onto : Function.Bijective (P.pull D O):=by
  apply chart_bijective D P.part P.restrict
  rintro z ⟨x,hx,e⟩
  obtain ⟨t,rfl⟩:=P.precise x ⟨z,e.symm⟩
  exact ⟨t,hx,inj ((P.square t).symm.trans e)⟩

def identification :
    ↥(sections D (j ⁻¹' (P.whole '' O))) ≃ₗ[ℂ] ↥(directSpace J F (D.pullback P.part) O):=
  LinearEquiv.ofBijective _ (P.onto inj D O)

theorem identification_natural {A B:Set (Poly J false × F)} (h:A⊆B)
    (s:sections D (j ⁻¹' (P.whole '' B))):
    P.identification inj D A (withinSection D (Set.preimage_mono (Set.image_mono h)) s)=
      tangentRestrictFlat J (D.pullback P.part) h (P.identification inj D B s):=rfl
end Patch
end LeanK6.PeriodMaps.Sphere.Geo.SNC
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open LocalCochains Filter Metric Topology Set
open scoped Classical
set_option maxHeartbeats 950000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 165000
set_option linter.unusedSectionVars false
variable {X Y Z V I:Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [AddCommGroup V] [Module ℂ V]

abbrev smoothPart (d c:ℕ):=Fin (d-c)→ℂ

variable (j:C(X,Y))

/-- A local model centered at each boundary point. The normal coordinates
are precisely the branches through that point; the complement upstairs is
the preimage where *all* of them are nonzero. -/
structure Boundary (d:ℕ) where
  emb:IsOpenEmbedding j
  count: ↥((Set.range j)ᶜ)→ℕ
  pos: ∀y,0<count y
  bound: ∀y,count y≤d
  patch: ∀y,letI : Nonempty (Fin (count y)):=Fin.pos_iff_nonempty.mp (pos y)
           Patch (Fin (count y)) (smoothPart d (count y)) j
  center: ∀y,letI : Nonempty (Fin (count y)):=Fin.pos_iff_nonempty.mp (pos y)
           (patch y).whole (fun _=>⟨0,by simp [window]⟩,0)=y.val

namespace Patch
variable {j} {J:Type} [Fintype J] [Nonempty J]
  {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (P:Patch J F j) (inj:Function.Injective j)
  (D:Atlas.Charts X (V≃ₗ[ℂ]V) I)
  (r:ℕ) [NeZero r] (x:Poly J true × F)
  (T:Gauge (D.pullback P.part) (tangentPower J r) x)

def cycleMap (O:Set (Poly J false × F)) (op:IsOpen O):
    ↥(sections D (j ⁻¹' (P.whole '' O))) ≃ₗ[ℂ]
      LinearMap.ker (truncDiff J r F (D.pullback P.part) x T O 0):=
  (P.identification inj D O).trans (deligneInitial J r F (D.pullback P.part) x T O op)

theorem cycleMap_natural {A B:Set (Poly J false × F)} (a:IsOpen A)
    (b:IsOpen B) (h:A⊆B) (s:sections D (j ⁻¹' (P.whole '' B))):
    truncRestrict J r F (D.pullback P.part) x T h 0 (P.cycleMap inj D r x T B b s).val =
      (P.cycleMap inj D r x T A a
        (withinSection D (Set.preimage_mono (Set.image_mono h)) s)).val:=
  deligneInitial_natural J r F (D.pullback P.part) x T a b h (P.identification inj D B s)

end Patch

namespace Boundary
variable {j} {d:ℕ} (A:Boundary j d) (o:X)
   [FiniteDimensional ℂ V] [Nontrivial V] (B:Atlas.Charts X (V ≃ₗ[ℂ] V) I)
def Marked : Prop :=
  ∀y,letI : Nonempty (Fin (A.count y)):=Fin.pos_iff_nonempty.mp (A.pos y)
     ∃s:Path o ((A.patch y).part (middle _,0)),
       ExternalCrossings (Fin (A.count y)) 0 (A.patch y).part s B

def IsMiddle (D:Atlas.Charts X (V ≃ₗ[ℂ] V) I) : Prop:=
  ∀y,letI : Nonempty (Fin (A.count y)):=Fin.pos_iff_nonempty.mp (A.pos y)
     Unchanged (Fin (A.count y)) (smoothPart d (A.count y)) (D.pullback (A.patch y).part) 0

theorem middle (h:A.Marked o B):A.IsMiddle (B.changeGroup (endZero ℂ V)):=by
  intro y
  letI : Nonempty (Fin (A.count y)):=Fin.pos_iff_nonempty.mp (A.pos y)
  obtain ⟨s,g⟩:=h y
  exact endZero_unchanged (Fin (A.count y)) _ 0 (A.patch y).part s B g

end Boundary
end LeanK6.PeriodMaps.Sphere.Geo.SNC
end
/-!
§4.6, lines 821–841. For a normal crossing atlas with powered meridians,
degenerating loops, and an inclusion in the rigid quotient, consider the
trace-zero adjoint E, including the case of rank-one W. The two assertions
concern the local middle extension and vanishing of degree-one direct-image
classes on every cover.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open LocalCochains Filter Metric Topology Set
open scoped Classical
set_option maxHeartbeats 950000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 165000
set_option linter.unusedSectionVars false
variable {X Y Z V I:Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [AddCommGroup V] [Module ℂ V]

namespace Boundary
open LocalSystems.Edge
variable {j:C(X,Y)} {d:ℕ} (A:Boundary j d) (o:X)
  [FiniteDimensional ℂ V] [Nontrivial V] (B:Atlas.Charts X (V ≃ₗ[ℂ] V) I)

theorem actual_adj :
    Changes.algebra (B.changeGroup (endZero ℂ V)) o =
      Adjoint.adj (Changes.algebra B o):= trace_adjoint o B

theorem edge [PathConnectedSpace X] [LocallyPathConnectedSpace X] (marked:A.Marked o B)
    (s:Set (FundamentalGroup X o)) (a:Seen j o s) (r:ℕ)
    (N:Subgroup (FundamentalGroup X o)) [N.Normal]
    (rels:N≤Subgroup.normalClosure ((fun t=>t^r) '' s))
    (ord:∀t∈s,t^r∈N) {E:Type*} [AddCommGroup E] [Module ℂ E]
    (ρ:(FundamentalGroup X o ⧸ N)→*Module.End ℂ E) (rigid:Rigid ρ)
    (inc:Summand (Adjoint.adj (Changes.algebra B o)) (ρ.comp (QuotientGroup.mk' N)))
    {L:Type*} (U:Cover Y L):
    A.IsMiddle (B.changeGroup (endZero ℂ V)) ∧
      Subsingleton (H1 (B.changeGroup (endZero ℂ V)) j U):=by
  refine ⟨A.middle o B marked,vanishing _ j U o s a r N rels ord ρ rigid ?_⟩
  rw [actual_adj]
  exact inc
end Boundary

end LeanK6.PeriodMaps.Sphere.Geo.SNC
end
