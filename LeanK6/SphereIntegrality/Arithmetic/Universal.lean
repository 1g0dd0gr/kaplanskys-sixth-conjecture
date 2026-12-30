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

public import LeanK6.SphereIntegrality.Arithmetic.Profinite
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Topology.Separation.Regular

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Closed-graph proof of the universal property for compact totally
disconnected target groups. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

namespace Prof
variable {Γ F : Type*} [Group Γ] [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [TotallyDisconnectedSpace F]

theorem extend [CompactSpace F] (ρ : Γ →* F) :
    ∃ r : Completion Γ →* F, Continuous r ∧ r.comp (iota Γ) = ρ := by
  let f := (iota Γ).prod ρ
  let C := f.range.topologicalClosure
  letI : CompactSpace C :=
    isCompact_iff_compactSpace.mp f.range.isClosed_topologicalClosure.isCompact
  let x := (MonoidHom.fst (Completion Γ) F).comp C.subtype
  let y := (MonoidHom.snd (Completion Γ) F).comp C.subtype
  have hx : Continuous x := continuous_fst.comp continuous_subtypeVal
  have hy : Continuous y := continuous_snd.comp continuous_subtypeVal
  have onto : Function.Surjective x := by
    intro z
    have c : IsClosed (Set.range x) := (isCompact_range hx).isClosed
    refine closure_minimal ?_ c (dense Γ z)
    rintro _ ⟨g,rfl⟩
    exact ⟨⟨f g,f.range.le_topologicalClosure ⟨g,rfl⟩⟩,rfl⟩
  have inj : Function.Injective x := by
    intro a b eq
    apply Subtype.ext
    refine Prod.ext eq ?_
    by_contra ne
    have ne' : 1 ∈ ({a.val.2⁻¹ * b.val.2} : Set F)ᶜ := by
      intro h
      exact ne (inv_mul_eq_one.mp (Eq.symm h))
    obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      isOpen_compl_singleton ne'
    let q := QuotientGroup.mk' N.toSubgroup
    have hq : Continuous q := QuotientGroup.continuous_mk
    obtain ⟨r,hr,er⟩ := extends_finite (q.comp ρ)
    have agree : ∀ t : C, r (x t) = q (y t) := by
      intro t
      have incl : (f.range : Set (Completion Γ × F)) ⊆
          {z : Completion Γ × F | r z.1 = q z.2} := by
        rintro _ ⟨g,rfl⟩
        exact DFunLike.congr_fun er g
      exact closure_minimal incl
        (isClosed_eq (hr.comp continuous_fst) (hq.comp continuous_snd)) t.property
    have e : q a.val.2 = q b.val.2 := (agree a).symm.trans ((congrArg r eq).trans (agree b))
    exact hN (QuotientGroup.eq.mp e) rfl
  let e := MulEquiv.ofBijective x ⟨inj,onto⟩
  have ce : Continuous e.toEquiv := hx
  have ci : Continuous e.symm := ce.homeoOfEquivCompactToT2.symm.continuous
  refine ⟨y.comp e.symm.toMonoidHom,hy.comp ci,?_⟩
  ext g
  let t : C := ⟨f g,f.range.le_topologicalClosure ⟨g,rfl⟩⟩
  exact congrArg y (e.symm_apply_apply t)

theorem extend_closure (ρ : Γ →* F) (hc : IsCompact (closure (Set.range ρ))) :
    ∃ r : Completion Γ →* F, Continuous r ∧ r.comp (iota Γ) = ρ := by
  let C := ρ.range.topologicalClosure
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hc
  obtain ⟨r,hr,er⟩ := extend
    (ρ.codRestrict C (fun g => ρ.range.le_topologicalClosure ⟨g,rfl⟩))
  refine ⟨C.subtype.comp r,continuous_subtypeVal.comp hr,?_⟩
  rw [MonoidHom.comp_assoc,er]
  rfl

end Prof
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
