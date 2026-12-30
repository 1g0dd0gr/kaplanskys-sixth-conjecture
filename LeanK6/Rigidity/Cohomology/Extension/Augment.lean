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

public import LeanK6.Rigidity.Cohomology.Extension.Flabby
public import LeanK6.Rigidity.Cohomology.Geometry.SNCAmbient
public import LeanK6.Rigidity.Cohomology.Boxes.Boxes
public import LeanK6.Rigidity.Cohomology.Boxes.Slide

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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

theorem portion {a b:Terms X V 1} (o:IsOpen s):
    Equivalent s a b ↔ ∀x∈s,oneRead a x=oneRead b x:=by
  constructor
  · intro h x hx
    obtain ⟨_,_,k,p⟩:=h x hx
    exact p _ fun _=>k
  · intro h x hx
    refine ⟨s,o,hx,?_⟩
    intro z hz
    have e:(fun _:Fin 1=>z 0)=z:=funext fun i=>congrArg z (Subsingleton.elim 0 i)
    simpa only [oneRead,e] using h _ (hz 0)

theorem portion_local (a:Terms X V 1) (o:IsOpen s):
    Equivalent s (delta a) 0 ↔ IsLocallyConstant (fun x:↥s=>oneRead a x.val):=by
  constructor
  · intro h
    change IsLocallyConstant (oneRead (pull (Subtype.val:↥s→X) a))
    rw [←zero_local (pull (Subtype.val:↥s→X) a),←pull_delta]
    intro x _
    obtain ⟨W,w,t,p⟩:=h x.val x.property
    exact ⟨Subtype.val ⁻¹' W,w.preimage continuous_subtypeVal,t,
      fun y hy=>p (Subtype.val ∘ y) hy⟩
  intro h x hx
  let U:↥s→V:=fun u=>oneRead a u.val
  let T:=U ⁻¹' {oneRead a x}
  have u:IsOpen T:=h.isOpen_fiber _
  refine ⟨Subtype.val '' T,o.isOpenMap_subtypeVal _ u,⟨⟨x,hx⟩,rfl,rfl⟩,?_⟩
  intro y hy
  have k (i:Fin 2):oneRead a (y i)=oneRead a x:=by
    obtain ⟨v,b,c⟩:=hy i
    rw [←c]; exact b
  rw [delta_pair,k 0,k 1,sub_self,Pi.zero_apply]

def blank (w:Stable e s) (f:ParallelOn e ρ s w) : X→V:=fun x=>
  if h:x∈s then f.val ⟨x,h⟩ else 0

def record (w:Stable e s) (f:ParallelOn e ρ s w):deck e ρ 1:=by
  refine ⟨oneWrite (blank e ρ w f),(zero_fixed _ _ _).mpr ?_⟩
  intro g x
  rw [oneRead_oneWrite]
  dsimp only [blank]
  by_cases h:x∈s
  · rw [dite_eq_left h,dite_eq_left (w g h)]
    exact (parallelOn_iff e ρ w f.val).mp f.property g ⟨x,h⟩
  · have j:e.move g x∉s:=by
      intro j
      have k:=w g⁻¹ j
      rw [e.undo] at k
      exact h k
    rw [dite_eq_right j,dite_eq_right h,map_zero]

theorem read_record (w:Stable e s) (f:ParallelOn e ρ s w) (x:X) (h:x∈s):
    oneRead (record e ρ w f).val x=f.val ⟨x,h⟩:=by
  exact dite_eq_left h

def opening (o:IsOpen s) (w:Stable e s) (f:ParallelOn e ρ s w):
    LinearMap.ker (boundary e ρ s 1):=by
  refine ⟨emit e ρ s 1 (record e ρ w f),?_⟩
  rw [LinearMap.mem_ker,boundary_emit,vanished]
  apply (portion_local _ o).mpr
  have k:(fun x:↥s=>oneRead (record e ρ w f).val x.val)=⇑f.val:=
    funext fun x=>read_record _ _ _ _ _ x.property
  rw [k]
  exact f.val.isLocallyConstant

theorem opening_bijective (o:IsOpen s) (w:Stable e s):
    Function.Bijective (opening e ρ o w):=by
  constructor
  · intro f g h
    have a:emit e ρ s 1 (record e ρ w f)=emit e ρ s 1 (record e ρ w g):=congrArg Subtype.val h
    rw [equal,portion o] at a
    apply Subtype.ext
    apply LocallyConstant.ext
    intro x
    have z:=a x.val x.property
    rwa [read_record _ _ _ _ _ x.property,read_record _ _ _ _ _ x.property] at z
  · rintro ⟨x,h⟩
    obtain ⟨a,rfl⟩:=enough e ρ _ _ x
    rw [LinearMap.mem_ker,boundary_emit,vanished] at h
    let f:LocallyConstant ↥s V:=⟨_,(portion_local a.val o).mp h⟩
    have k:∀ g (z:↥s),f ((e.restricted w).move g z)=(ρ g).symm (f z):=
      fun g z=>(zero_fixed e ρ a.val).mp a.property g z.val
    refine ⟨⟨f,k⟩,Subtype.ext ((equal _ _ _ _).mpr ((portion o).mpr ?_))⟩
    intro z hz
    exact read_record _ _ _ _ z hz

theorem opening_cut (o:IsOpen s) (u:IsOpen t) (w:Stable e s) (v:Stable e t) (h:t⊆s)
    (f:ParallelOn e ρ s w):
    cut e ρ h 1 (opening e ρ o w f).val=
      (opening e ρ u v (restrictParallelOn e ρ w v h f)).val:=by
  change emit e ρ t 1 (record e ρ w f)=emit e ρ t 1 (record e ρ v _)
  rw [equal,portion u]
  intro x hx
  rw [read_record _ _ _ _ _ (h hx),read_record _ _ _ _ _ hx]
  rfl

end LeanK6.PeriodMaps.Sphere.Geo.LocalCochains
end
