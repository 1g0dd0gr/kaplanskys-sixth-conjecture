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

public import LeanK6.Moduli.Stacks.NormalAction.Radius
public import LeanK6.Moduli.Stacks.Orbifolds.ActionMap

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

abbrev Obj := Action.Chart X.M

def disc (p : X.Obj) := ball (0 : X.E) (X.size p.val).r

def axis (p : X.Obj) : C(X.E,X.Obj) :=
  (Action.chartHomeo X.M).symm.toContinuousMap.comp (X.plane p.val)

theorem axis_zero (p : X.Obj) : X.axis p 0 = p :=
  congrArg (Action.Chart.mk) (X.centre p.val)

theorem inside {p : X.Obj} : X.disc p ⊆ ball 0 (X.K.r p.val) :=
  ball_subset_ball (X.size _).le

theorem zero (p : X.Obj) : (0 : X.E) ∈ X.disc p := mem_ball_self (X.size _).pos

theorem embed (p : X.Obj) : IsOpenEmbedding ((X.disc p).domRestrict (X.axis p)) := by
  have h (z : X.disc p) : X.axis p z = (Action.chartHomeo X.M).symm (X.K.c p.val z) :=
    congrArg Action.Chart.mk ((X.size p.val).eq _ z.property)
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap ((X.axis p).continuous.comp
    (continuous_subtypeVal (p:=fun x => x ∈ X.disc p)))
  · intro z w e
    have := X.plain p.val
    exact Subtype.ext (X.K.inj p.val (X.inside z.property) (X.inside w.property)
      ((Action.chartHomeo X.M).symm.injective ((h z).symm.trans (e.trans (h w)))))
  intro V o
  have e : (X.disc p).domRestrict (X.axis p) '' V =
      (Action.chartHomeo X.M).symm '' (X.K.c p.val '' (Subtype.val '' V)) := by
    rw [image_image,image_image]
    exact image_congr (fun z _ => h z)
  erw [e]
  exact (Action.chartHomeo X.M).symm.isOpenMap _
    (X.K.image _ _ ((image_subset_iff.mpr fun z _ => X.inside z.property))
      (isOpen_ball.isOpenMap_subtypeVal _ o))

theorem separated : IsClosed {p : X.Obj × X.Obj | Nonempty (p.1 ⟶ p.2)} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨u,v⟩ e
  have m := ((Action.chartHomeo X.M).continuous.tendsto u).prodMap_nhds
    ((Action.chartHomeo X.M).continuous.tendsto v)
  filter_upwards [m.eventually (X.nearby u.val v.val)] with z hz
  exact fun ⟨g⟩ => e ⟨⟨g.val,hz g.val g.property⟩⟩

theorem cocompact : ∃ L : Set X.Obj, IsCompact L ∧ ∀ p : X.Obj, ∃ q ∈ L, Nonempty (p ⟶ q) := by
  obtain ⟨L,h,k⟩ := X.K.compact
  refine ⟨_,h.image (Action.chartHomeo X.M).symm.continuous,fun p => ?_⟩
  obtain ⟨g,a⟩ := k p.val
  exact ⟨_,⟨_,a,rfl⟩,⟨⟨g⁻¹,inv_smul_smul g p.val⟩⟩⟩

instance inertia (p : X.Obj) : Finite (p ⟶ p) := (X.finite p.val).to_subtype

end Manifold

end LeanK6.Divisibility.NormalAction
end

