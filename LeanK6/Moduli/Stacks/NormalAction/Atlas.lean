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

public import LeanK6.Moduli.Stacks.NormalAction.Local

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.NormalAction
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations Uniformization
open Set Filter Topology Metric Elliptic
open scoped Classical ContDiff ComplexConjugate RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000


namespace Manifold
variable (X : Manifold)

def normal : Uniformization.Normal X.atlas where
  E := X.E
  c := X.axis
  r p := (X.size p.val).r
  a p := X.K.a p.val
  pos _ := (X.size _).pos
  centre := X.axis_zero
  embedding := X.embed
  group p := X.turns p.val
  finite p := X.finite_turns p.val
  inertia := X.inertia
  isotropy p _ a _ b f := X.small_motion p a b f
  smooth p := (X.K.smooth p.val).mono (X.inside (p:=p))
  symm p _ h := X.K.symm p.val _ (X.inside (p:=p) h)
  posdef p _ h := X.K.posdef p.val _ (X.inside (p:=p) h)
  one p := X.K.one p.val
  flat p := X.K.flat p.val
  change := by
    intro p q x a y b f
    have e : X.K.c q.val y = f.val⁻¹ • X.K.c p.val x := by
      rw [← (X.size p.val).eq x a,← (X.size q.val).eq y b]
      exact (inv_smul_eq_iff.mpr f.property.symm).symm
    obtain ⟨φ,N,o,m,_,z,d,_,r,t⟩ :=
      X.K.change p.val q.val _ x (X.inside (p:=p) a) y (X.inside (p:=q) b) e
    have s : ContinuousAt φ y := d.continuousOn.continuousAt (o.mem_nhds m)
    have n : X.disc q ∩ N ∩ φ ⁻¹' X.disc p ∈ 𝓝 y :=
      inter_mem (inter_mem (isOpen_ball.mem_nhds b) (o.mem_nhds m))
        (s.preimage_mem_nhds (isOpen_ball.mem_nhds (by rwa [z])))
    obtain ⟨δ,hδ,S⟩ := Metric.mem_nhds_iff.mp n
    have k : IsPathConnected (ball y δ) := (convex_ball _ _).isPathConnected ⟨_,mem_ball_self hδ⟩
    have u : ball y δ ⊆ N := fun _ h => (S h).1.2
    have w (v : X.E) (hv : v ∈ ball y δ) :
        f.val • X.plane q.val v = X.plane p.val (φ v) := by
      rw [(X.size q.val).eq v (S hv).1.1,(X.size p.val).eq _ (S hv).2,r v (u hv),smul_inv_smul]
    let c := (d.mono u).continuousOn
    exact ⟨φ,_,mem_ball_self hδ,moveChart f.val k c w,z,moveChart_app f k c w _ z,
      isOpen_ball,fun _ h => (S h).1.1,d.mono u,fun _ h => (S h).2,fun v hv => t v (u hv)⟩
  separated := X.separated
  compact := X.cocompact

theorem chart_eq (p : X.Obj) {z : X.E} (hz : z ∈ X.disc p) :
    X.normal.c p z = (⟨X.K.c p.val z⟩ : X.Obj) :=
  congrArg Action.Chart.mk ((X.size p.val).eq z hz)

theorem agrees (p : X.Obj) :
    ∀ᶠ z in 𝓝 (0:X.E), X.normal.c p z = (⟨X.K.c p.val z⟩ : X.Obj) :=
  Eventually.mono (ball_mem_nhds _ (X.size p.val).pos) (fun _ => X.chart_eq p)

end Manifold

end LeanK6.Divisibility.NormalAction
end

