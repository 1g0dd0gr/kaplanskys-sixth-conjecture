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

public import LeanK6.Rigidity.Cohomology.Extension.MiddleExtension
public import LeanK6.Rigidity.Cohomology.Geometry.SNCDeckAveraging
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Flabby resolution for finite Kummer covers. Cochains are strict deck
invariants, modulo equality near the diagonal. Positive arity starts at 1. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.LocalCochains
open Finset
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 3400
set_option linter.unusedSectionVars false
variable {X Y V:Type*} [AddCommGroup V] {n:ℕ}
variable {Γ:Type*} [Group Γ] [TopologicalSpace X] [Module ℂ V]
   (e:Rotation Γ X) (ρ:Γ→*(V≃ₗ[ℂ]V))
   {s t u:Set X}

def deck (n:ℕ):Submodule ℂ (Terms X V n) where
  carrier:= {x|Fixed e ρ x}
  zero_mem':=fun _=>map_zero _
  add_mem':=fun {x y} p q g=>by rw [map_add,p g,q g]
  smul_mem':=fun c _ p g=>by rw [map_smul,p g]

def negligible (s:Set X) (n:ℕ): Submodule ℂ (deck e ρ n) where
  carrier:={x|Equivalent s x.val 0}
  zero_mem':=Equivalent.steady _ _
  add_mem':=by
    intro a b h k x hx
    obtain ⟨W,o,b',p⟩:=h x hx
    obtain ⟨T,u,c',q⟩:=k x hx
    refine ⟨W∩T,o.inter u,⟨b',c'⟩,?_⟩
    intro z hz
    change a.val z+b.val z=0
    rw [p z (fun i=>(hz i).1),q z (fun i=>(hz i).2),Pi.zero_apply,zero_add]
  smul_mem':=by
    intro c a h
    have y:=equivalent_smul (show Equivalent s a.val 0 from h) c
    rw [smul_zero] at y
    exact y

abbrev Layer (s:Set X) (n:ℕ):=↥(deck e ρ n) ⧸ negligible e ρ s n

def emit (s:Set X) (n:ℕ):deck e ρ n→ₗ[ℂ] Layer e ρ s n:=
  (negligible e ρ s n).mkQ

theorem enough (s:Set X) (n:ℕ):Function.Surjective (emit e ρ s n):=
  Submodule.mkQ_surjective _

theorem equal (a b:deck e ρ n) :
    emit e ρ s n a=emit e ρ s n b↔Equivalent s a.val b.val:=by
  rw [←sub_eq_zero,←map_sub]
  change (Submodule.Quotient.mk (a-b):Layer e ρ s n)=0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  change Equivalent s (a.val-b.val) 0 ↔ _
  constructor
  · intro h x hx
    obtain ⟨W,o,c,r⟩:=h x hx
    exact ⟨W,o,c,fun z hz=>sub_eq_zero.mp (r z hz)⟩
  · intro h
    simpa only [sub_self] using! h.minus (Equivalent.steady s b.val)

theorem vanished (a:deck e ρ n) :
    emit e ρ s n a=0↔Equivalent s a.val 0:=
  (show (0:Layer e ρ s n)=emit e ρ s n 0 from (map_zero _).symm) ▸
    (equal e ρ (s:=s) a 0)

def cut (h:s⊆t) (n:ℕ):Layer e ρ t n→ₗ[ℂ] Layer e ρ s n:=
  (negligible e ρ t n).liftQ (emit e ρ s n)
    fun a k=>(vanished e ρ a).mpr ((show Equivalent t a.val 0 from k).mono h)

@[simp] theorem cut_emit (h:s⊆t) (a:deck e ρ n):
    cut e ρ h n (emit e ρ t n a)=emit e ρ s n a:=rfl

theorem flabby (h:s⊆t) (n:ℕ):Function.Surjective (cut e ρ h n):=by
  intro y
  obtain ⟨a,rfl⟩:=enough e ρ s n y
  exact ⟨emit e ρ t n a,rfl⟩

theorem trans (h:s⊆t) (k:t⊆u) (a:Layer e ρ u n):
    cut e ρ h n (cut e ρ k n a)=cut e ρ (h.trans k) n a:=by
  obtain ⟨b,rfl⟩:=enough e ρ _ _ a
  rfl

def bump (n:ℕ):deck e ρ n→ₗ[ℂ] deck e ρ (n+1) where
  toFun a:=⟨delta a.val,fun g=>by rw [twist_delta,a.property g]⟩
  map_add' a b:=Subtype.ext (delta_add _ _)
  map_smul' c a:=Subtype.ext (delta_smul c a.val)

def boundary (s:Set X) (n:ℕ):Layer e ρ s n→ₗ[ℂ] Layer e ρ s (n+1):=
  (negligible e ρ s n).liftQ ((emit e ρ s (n+1)).comp (bump e ρ n)) (by
    intro a ha
    apply (vanished e ρ (s:=s) (bump e ρ n a)).mpr
    have b:=(show Equivalent s a.val 0 from ha).d
    rw [delta_zero] at b
    exact b)

@[simp] theorem boundary_emit (a:deck e ρ n):
    boundary e ρ s n (emit e ρ s n a)=emit e ρ s (n+1) (bump e ρ n a):=rfl

theorem complex (a:Layer e ρ s n):
    boundary e ρ s (n+1) (boundary e ρ s n a)=0:=by
  obtain ⟨b,rfl⟩:=enough e ρ _ _ a
  rw [boundary_emit,boundary_emit,vanished]
  change Equivalent s (delta (delta b.val)) 0
  rw [delta_delta]
  exact Equivalent.steady _ _

theorem natural (h:s⊆t) (a:Layer e ρ t n):
    boundary e ρ s n (cut e ρ h n a)=cut e ρ h (n+1) (boundary e ρ t n a):=by
  obtain ⟨b,rfl⟩:=enough e ρ _ _ a
  rfl

end LeanK6.PeriodMaps.Sphere.Geo.LocalCochains
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.LocalCochains
open Finset
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 3400
set_option linter.unusedSectionVars false
variable {X Y V:Type*} [AddCommGroup V] {n:ℕ}
variable {Γ:Type*} [Group Γ] [TopologicalSpace X] [Module ℂ V]
   (e:Rotation Γ X) (ρ:Γ→*(V≃ₗ[ℂ]V))
   {s t u:Set X}

theorem localize {I:Type*} (S:I→Set X) (cover:s=⋃i,S i) (sub:∀i,S i⊆s)
    (a b:Layer e ρ s n) (h:∀i,cut e ρ (sub i) n a=cut e ρ (sub i) n b):
    a=b:=by
  obtain ⟨f,rfl⟩:=enough e ρ _ _ a
  obtain ⟨g,rfl⟩:=enough e ρ _ _ b
  rw [equal]
  intro x hx
  rw [cover] at hx
  obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hx
  exact (equal e ρ (s:=S i) f g).mp (h i) x hi

theorem actual {f:deck e ρ n} : GermFixed e ρ s f.val:=by
  intro g
  rw [f.property g]
  exact Equivalent.steady _ _

variable [Fintype Γ]

theorem unravel (w:Stable e s) (a:Layer e ρ s (n+1)) (z:boundary e ρ s (n+1) a=0)
    (h:Sound V s n):∃b:Layer e ρ s n,boundary e ρ s n b=a:=by
  obtain ⟨f,rfl⟩:=enough e ρ _ _ a
  rw [boundary_emit,vanished] at z
  obtain ⟨g,gi,gf⟩:=strict_primitive e ρ w h (actual e ρ (f:=f)) z
  exact ⟨emit e ρ s n ⟨g,gi⟩,(equal e ρ _ _).mpr gf⟩
 
theorem exact_layer (w:Stable e s) (h:Sound V s n):
    ∀x:Layer e ρ s (n+1),boundary e ρ s (n+1) x=0 ↔ ∃y:Layer e ρ s n,boundary e ρ s n y=x:=by
  intro x
  exact ⟨fun z=>unravel e ρ w x z h,by rintro ⟨a,rfl⟩;exact complex e ρ a⟩

end LeanK6.PeriodMaps.Sphere.Geo.LocalCochains
end

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.LocalCochains
open Finset
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 3400
set_option linter.unusedSectionVars false
variable {X Y V:Type*} [AddCommGroup V] {n:ℕ}
variable {Γ:Type*} [Group Γ] [MetricSpace X] [Module ℂ V]
   (e:Rotation Γ X) (ρ:Γ→*(V≃ₗ[ℂ]V))
   {s t u:Set X} [Fintype Γ]

/-- Full sheaf gluing on any stable open cover. -/
theorem sheaf {I:Type*} (S:I→Set X) (cover:s=⋃i,S i) (sub:∀i,S i⊆s)
    (op:∀i,IsOpen (S i)) (w:∀i,Stable e (S i))
    (a:∀i,Layer e ρ (S i) (n+1)) (h:∀i j,
      cut e ρ (Set.inter_subset_left (s:=S i) (t:=S j)) (n+1) (a i)=
      cut e ρ Set.inter_subset_right (n+1) (a j)):
    ∃!b:Layer e ρ s (n+1),∀i,cut e ρ (sub i) (n+1) b=a i:=by
  suffices ∃b:Layer e ρ s (n+1),∀i,cut e ρ (sub i) (n+1) b=a i by
    obtain ⟨b,z⟩:=this
    exact ⟨b,z,fun d k=>localize e ρ S cover sub d b fun i=>(k i).trans (z i).symm⟩
  cases isEmpty_or_nonempty I with
  | inl ie=> exact ⟨0,fun i=>isEmptyElim i⟩
  | inr ni=>
    choose f df using fun i=>enough e ρ _ _ (a i)
    have A (i j:I):Equivalent (S i∩S j) (f i).val (f j).val:=by
      have k:=h i j
      rw [←df i,←df j,cut_emit,cut_emit,equal] at k
      exact k
    obtain ⟨g,v⟩:=patch_family (F:=fun i=>(f i).val) op A
    refine ⟨emit e ρ s (n+1) ⟨reynolds e ρ g,reynolds_fixed e ρ g⟩,?_⟩
    intro i
    rw [←df i,cut_emit,equal]
    exact (reynolds_equivalent e ρ (w i) (v i)).chain
      (reynolds_rep e ρ (actual e ρ (f:=f i)))

end LeanK6.PeriodMaps.Sphere.Geo.LocalCochains
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.LocalCochains
open Finset
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 3400
set_option linter.unusedSectionVars false
variable {X Y V:Type*} [AddCommGroup V] {n:ℕ}
variable {Γ:Type*} [Group Γ] [MetricSpace X] [Module ℂ V]
   (e:Rotation Γ X) (ρ:Γ→*(V≃ₗ[ℂ]V))
   {s t u:Set X} [Fintype Γ]

variable [TopologicalSpace Y] {q:X→Y}

/-- The Kummer map has finite orbit fibres; the definition also works with
fixed points and ramification, without treating the map as a covering map. -/
structure Descent (e:Rotation Γ X) (q:X→Y) : Prop where
  cont:Continuous q
  op:IsOpenMap q
  surj:Function.Surjective q
  exact:∀x z,q z=q x ↔ ∃g:Γ,e.move g x=z

namespace Descent
variable {e} {y:Y} (p:Descent e q)
include p

theorem anchor (W:Set Y):Stable e (q ⁻¹' W):=by
  intro g x hx
  have h:= (p.exact x (e.move g x)).mpr ⟨g,rfl⟩
  exact (show q (e.move g x)∈W from h.symm ▸ (show q x∈W from hx))

theorem fiber (y:Y):(q ⁻¹' {y}:Set X).Finite:=by
  obtain ⟨x,rfl⟩:=p.surj y
  refine (Set.finite_range (fun g:Γ=>e.move g x)).subset ?_
  exact fun z a=>(p.exact _ _).mp a

theorem shrink {W:Set X} (op:IsOpen W) (h:q ⁻¹' {y}⊆W):
    ∃T:Set Y,IsOpen T ∧ y∈T ∧ q ⁻¹' T⊆W:=by
  obtain ⟨x,rfl⟩:=p.surj y
  let U:=⋂g:Γ,e.move g ⁻¹' W
  refine ⟨q '' U,p.op U (isOpen_iInter_of_finite (fun g=>op.preimage (e.move g).continuous)),?_,?_⟩
  · exact ⟨x,Set.mem_iInter.mpr (fun g=>h ((p.exact _ _).mpr ⟨g,rfl⟩)),rfl⟩
  rintro z ⟨a,u,h⟩
  obtain ⟨g,rfl⟩:=(p.exact a z).mp h.symm
  exact Set.mem_iInter.mp u g

theorem primitive (O:Set Y) (op:IsOpen O) (hy:y∈O) (f:Terms X V (n+2))
    (z:Equivalent (q ⁻¹' O) (delta f) 0):
    ∃W:Set Y,IsOpen W ∧ y∈W ∧ W⊆O ∧ ∃g:Terms X V (n+1),
      Equivalent (q ⁻¹' W) (delta g) f:=by
  let S:=q ⁻¹' {y}
  obtain ⟨x,hx⟩:=p.surj y
  letI:Nonempty ↥S:=⟨⟨x,hx⟩⟩
  obtain ⟨U,hU,sep⟩:=(p.fiber y).t2_separation
  choose C oc c r using fun a:↥S=>z a.val (show q a.val∈O by rw [show q a.val=y from a.property];exact hy)
  let B (a:↥S):=U a.val∩C a
  have b (a:↥S):IsOpen (B a):=(hU _).2.inter (oc a)
  have near: S⊆⋃a:↥S,B a:=fun a ha=>Set.mem_iUnion.mpr ⟨⟨a,ha⟩,(hU _).1,c _⟩
  obtain ⟨V',ov,yv,sub⟩:=p.shrink (isOpen_iUnion b) near
  let t:=fun a:↥S=>headPut a.val f
  have patcher (i j:↥S):Match (B i∩B j) (t i) (t j):=by
    intro a ha
    have e:i=j:=by
      apply Subtype.ext
      by_contra ne
      exact Set.disjoint_left.mp (sep i.property j.property ne) ha.1.1 ha.2.1
    exact ⟨Set.univ,isOpen_univ,Set.mem_univ a,fun _ _=>by rw [e]⟩
  obtain ⟨g,gg⟩:=patch_family b patcher
  refine ⟨V'∩O,ov.inter op,⟨yv,hy⟩,Set.inter_subset_right,g,?_⟩
  intro a ha
  obtain ⟨i,hi⟩:=Set.mem_iUnion.mp (sub ha.1)
  obtain ⟨T,l,b',q'⟩:=(show Equivalent (B i) g (t i) from gg i).d a hi
  refine ⟨T∩C i,l.inter (oc i),⟨b',hi.2⟩,?_⟩
  intro v hv
  rw [q' v (fun j=>(hv j).1)]
  have e:=(r i).head (c i) v (fun j=>(hv j).2)
  rw [head_step,head_nil,Pi.sub_apply,Pi.zero_apply] at e
  exact (sub_eq_zero.mp e).symm

theorem resolved (O:Set Y) (op:IsOpen O) (hy:y∈O) (a:Layer e ρ (q ⁻¹' O) (n+2))
    (z:boundary e ρ _ _ a=0):
    ∃W:Set Y,IsOpen W ∧ y∈W ∧ ∃h:W⊆O,∃b:Layer e ρ (q ⁻¹' W) (n+1),
      boundary e ρ _ _ b=cut e ρ (Set.preimage_mono h) _ a:=by
  obtain ⟨f,rfl⟩:=enough e ρ _ _ a
  rw [boundary_emit,vanished] at z
  obtain ⟨W,o,k,h,g,eq⟩:=p.primitive O op hy f.val z
  refine ⟨W,o,k,h,emit e ρ _ _ ⟨reynolds e ρ g,reynolds_fixed e ρ g⟩,?_⟩
  rw [boundary_emit,cut_emit,equal]
  change Equivalent _ (delta (reynolds e ρ g)) _
  rw [←reynolds_delta]
  exact (reynolds_equivalent e ρ (p.anchor W) eq).chain
    (reynolds_rep e ρ (actual e ρ (f:=f)))

end Descent

end LeanK6.PeriodMaps.Sphere.Geo.LocalCochains
end
