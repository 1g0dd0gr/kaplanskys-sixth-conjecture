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

public import LeanK6.Moduli.Stacks.Uniformization.Identify

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Uniformization
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open Set Filter Topology Metric
open scoped Classical unitInterval ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000
variable {A B C : Orbifold.Atlas} {o x y z : A.Orb} {b : B.Orb}

open Elliptic
open scoped RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

section
variable {X Y Γ Δ : Type} [Group Γ] [Group Δ] [MulAction Γ X] [MulAction Δ Y]
  (K : ClosedHermitianForm Γ X) (m : Γ ≃* Δ) (f : X ≃ Y) (e : ∀ g x, f (g • x) = m g • f x)

@[instance_reducible]
def movedTopology := TopologicalSpace.induced f.symm K.top

def moveHomeo : letI := K.top; letI := movedTopology K f; X ≃ₜ Y := by
  let _ := K.top
  let _ := movedTopology K f
  exact ⟨f,continuous_induced_rng.mpr (by simpa using (continuous_id : Continuous (id : X → X))),
    continuous_induced_dom⟩

include e in
theorem inverse_move (g : Δ) (x : Y) : f.symm (g • x) = m.symm g • f.symm x := by
  apply f.injective
  rw [Equiv.apply_symm_apply,e,MulEquiv.apply_symm_apply,Equiv.apply_symm_apply]

def movedRotations (p : X) : Rotations ℂ (f ∘ K.c p) (K.r p) where
  G := (K.chart p).G
  turn := (K.chart p).turn
  unit := (K.chart p).unit
  mul := (K.chart p).mul
  faithful := (K.chart p).faithful
  fixed g x hx := congrArg f ((K.chart p).fixed g x hx)
  orbit x hx y hy h := (K.chart p).orbit x hx y hy (f.injective h)

def transferred (e : ∀ g x, f (g • x) = m g • f x) : ClosedHermitianForm Δ Y where
  E := K.E
  top := movedTopology K f
  t2 := by
    let _ := K.top
    let _ := movedTopology K f
    have := K.t2
    exact (moveHomeo K f).t2Space
  conn := by
    let _ := K.top
    let _ := movedTopology K f
    have := K.conn
    exact (moveHomeo K f).surjective.denseRange.preconnectedSpace (moveHomeo K f).continuous
  c y := f ∘ K.c (f.symm y)
  r y := K.r (f.symm y)
  a y := K.a (f.symm y)
  pos _ := K.pos _
  centre y := by rw [Function.comp_apply,K.centre,Equiv.apply_symm_apply]
  chart y := movedRotations K f _
  cont y := by
    let _ := K.top
    let _ := movedTopology K f
    exact (moveHomeo K f).continuous.comp_continuousOn (K.cont (f.symm y))
  image := by
    let _ := K.top
    let _ := movedTopology K f
    intro u S sub h
    rw [image_comp]
    exact (moveHomeo K f).isOpenMap _ (K.image _ _ sub h)
  smooth _ := K.smooth _
  symm _ := K.symm _
  posdef _ := K.posdef _
  one _ := K.one _
  flat _ := K.flat _
  change := by
    intro p q g x hx y hy a
    have j : K.c (f.symm q) y = m.symm g • K.c (f.symm p) x := by
      apply f.injective
      rw [e,MulEquiv.apply_symm_apply]
      exact a
    obtain ⟨φ,N,op,b,sub,r,s,t,c,d⟩ := K.change _ _ _ _ hx _ hy j
    refine ⟨φ,N,op,b,sub,r,s,t,?_,d⟩
    intro z hz
    rw [Function.comp_apply,c _ hz,e,MulEquiv.apply_symm_apply]
    rfl
  proper := by
    let _ := K.top
    let _ := movedTopology K f
    intro S h
    have d := K.proper _ (h.image (moveHomeo K f).symm.continuous)
    refine (d.preimage m.symm.injective.injOn).subset ?_
    rintro g ⟨v,hv,w⟩
    exact ⟨f.symm v,⟨v,hv,rfl⟩,g • v,w,inverse_move m f e g v⟩
  compact := by
    let _ := K.top
    let _ := movedTopology K f
    obtain ⟨S,h,r⟩ := K.compact
    refine ⟨f '' S,h.image (moveHomeo K f).continuous,fun v => ?_⟩
    obtain ⟨g,j⟩ := r (f.symm v)
    exact ⟨m g,_,j,by rw [e,Equiv.apply_symm_apply]⟩

end

end LeanK6.Divisibility.Uniformization
end

