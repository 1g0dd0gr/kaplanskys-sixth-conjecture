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

public import LeanK6.Rigidity.Boundary.PowerSumCurve
public import LeanK6.ColoredSpheres.Cabling.FourGroup
public import LeanK6.Rigidity.PeriodMaps.Canonical

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace LeanK6.Divisibility.BoundaryRigidity
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo
open Topology Filter

variable {m r : ℕ} [NeZero r]

/-- The quotient by conjugates of the elementary squares remembers
precisely the permutation. -/
theorem ordered_of_positions {g : Disk m} (hg : positions m g = 1) : g ∈ ordered m := by
  let π := QuotientGroup.mk' (ordered m)
  have walk (b : Disk m) (σ : Perm m) :
      π (positive (σ * positions m b)) = π (positive σ) * π b := by
    induction b using disk_induction generalizing σ with
    | one => rw [map_one,map_one,mul_one,mul_one]
    | atom i =>
      by_cases hi : i+1 < m
      · let a : Sphere.Geo.Edge m := ⟨i,hi⟩
        change π (positive (σ * positions m (gen m a.i))) = π (positive σ) * π (gen m a.i)
        rw [edge_project]
        rcases lt_or_gt_of_ne (σ.injective.ne a.lt.ne) with up|down
        · rw [positive.ascend (a := a) up,map_mul]
        · have e : π (gen m a.i) * π (gen m a.i) = 1 := by
            rw [← map_mul,← pow_two]
            exact (QuotientGroup.eq_one_iff _).mpr (gen_sq _)
          rw [positive.rule σ a down,map_mul,mul_assoc,e,mul_one]
      · rw [(relations m).small i (by omega),map_one,map_one,mul_one,mul_one]
    | mul b c hb hc => rw [map_mul,map_mul,← mul_assoc,hc,hb,mul_assoc]
    | inv b hb =>
      rw [map_inv,map_inv,eq_mul_inv_iff_mul_eq,← hb,mul_assoc,inv_mul_cancel,mul_one]
  have k := walk g 1
  rw [hg,mul_one,positive.one,map_one,one_mul] at k
  exact (QuotientGroup.eq_one_iff _).mp k.symm

theorem quiet_ordered {g : Disk m} (hg : g ∈ still m r) : g ∈ ordered m := by
  let u := Univ.roots r (Univ.base m)
  have k := u.rank_smul g
  rw [mem_still.mp hg u] at k
  exact ordered_of_positions (mul_right_cancel (k.symm.trans (one_mul _).symm))

/-- The fibre of the labelled cover over the Fermat curve is one orbit
under motions of the ordered points. -/
theorem labels_related {p q : Labelled 3 r} (e : p.proj = q.proj) :
    ∃ g ∈ ordered 3, p = g • q := by
  obtain ⟨⟨_,g,hg,rfl⟩,hc⟩ := p.patch.ratio q.patch p.mem_patch (e ▸ q.mem_patch)
  refine ⟨g, quiet_ordered hg, ?_⟩
  have eq : p.proj = (g • q).proj := e.trans (still_stable hg q.proj).symm
  apply Labelled.ext eq
  have hk := Labelled.smul_patch g q
  rw [still_stable hg] at hk
  rw [e] at hc ⊢
  apply Eventually.frequently
  filter_upwards [hc,hk] with z h₁ h₂
  rw [mem_still.mp (inv_mem hg) z] at h₂
  exact h₁.trans h₂.symm

/-- The coarse parameter of the labelled four-point sphere. -/
def projection (p : Labelled 3 r) : OnePoint ℂ := PowerSumCurve.coarse p.proj

theorem projection_quotient : IsQuotientMap (projection (r := r)) := by
  have q : IsQuotientMap (Bundle.TotalSpace.proj : Labelled 3 r → Stable 3 r) :=
    Labelled.isCoveringMap.isOpenMap.isQuotientMap Labelled.continuous_proj
      (fun x => ⟨lifted x, lifted_proj _⟩)
  exact PowerSumCurve.coarse_quotient.comp q

theorem projection_orbit (p q : Labelled 3 r) :
    projection p = projection q ↔ p ∈ MulAction.orbit (Twisted 3 r) q := by
  constructor
  · intro h
    obtain ⟨b,hb,h'⟩ := PowerSumCurve.coarse_fiber (x := p.proj) (y := q.proj) h
    obtain ⟨a,ha,h''⟩ := labels_related (q := b • q) h'
    refine ⟨QuotientGroup.mk' _ ((⟨a*b,mul_mem ha hb⟩,1) : Motion 3), ?_⟩
    exact (mul_smul a b q).trans h''.symm
  · rintro ⟨g,hg⟩
    obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective _ g
    subst p
    exact PowerSumCurve.coarse_pure v.1.property q.proj

/-- A sufficiently small neighbourhood has only stabilizer intersections.
Here `bar_apart` supplies the local finiteness directly on the covering. -/
theorem projection_slices (x : Labelled 3 r) :
    ∃ U ∈ 𝓝 x, ∀ g : Twisted 3 r, ((g • ·) '' U ∩ U).Nonempty → g • x = x := by
  obtain ⟨U,hU,V,hV,apart⟩ := bar_apart x x
  let W := U ∩ V
  let F := {g : Twisted 3 r | ((g • ·) '' W ∩ W).Nonempty ∧ g • x ≠ x}
  have ff : Set.Finite F := by
    refine (apart.preimage' (f := Labelled.classes 3 r) (fun b _ => classes_finite b)).subset ?_
    rintro g ⟨⟨_,⟨z,hz,rfl⟩,hg⟩,-⟩
    exact ⟨z,hz.1,hg.2⟩
  have : Finite F := ff
  choose u v hu hv d using fun g : F => t2_separation_nhds g.property.2
  refine ⟨W ∩ ⋂ g : F, (g.val • ·) ⁻¹' u g ∩ v g,
    inter_mem (inter_mem hU hV) (iInter_mem.mpr fun g =>
      inter_mem ((continuous_const_smul _).continuousAt (hu g)) (hv g)), ?_⟩
  rintro g ⟨_,⟨a,ha,rfl⟩,hb⟩
  by_contra ne
  let k : F := ⟨g,⟨_,⟨a,ha.1,rfl⟩,hb.1⟩,ne⟩
  exact (d k).le_bot ⟨(Set.mem_iInter.mp ha.2 k).1,(Set.mem_iInter.mp hb.2 k).2⟩

theorem finite_inertia (x : Labelled 3 r) :
    (MulAction.stabilizer (Twisted 3 r) x : Set (Twisted 3 r)).Finite :=
  (twisted_proper (isCompact_singleton (x := x))).subset fun _ h => ⟨x,rfl,h⟩

/-- §4.4. The trivial system on the stack X₄ has vanishing H¹. -/
theorem coarse_principal {V : Type*} [AddCommGroup V] [Module ℂ V]
    (p : Period ℂ (Four.Framed r) V) (triv : ∀ g, p.T g = 1) : p.Principal :=
  p.principal_of_surjective (fourGroup r).symm.toMonoidHom (fourGroup r).symm.surjective
    (Coarse.period projection projection_quotient projection_orbit projection_slices finite_inertia
      _ fun _ => triv _)

theorem line_h1 (r : ℕ) [NeZero r] :
    Subsingleton (Cochain.H1 (1 : Four.Framed r →* Module.End ℂ ℂ)) := by
  apply (Cochain.rigid_iff _).mp
  intro p hp
  exact coarse_principal p (by rw [hp]; exact fun _ => rfl)

end LeanK6.Divisibility.BoundaryRigidity
end
