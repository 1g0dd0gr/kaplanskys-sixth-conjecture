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

public import LeanK6.Rigidity.DiskPeriods.Flat

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 8100

namespace LeanK6.Divisibility.BoundaryRigidity.Disks
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon Atlas
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.Statements.Boundary LeanK6.ColoredSpheres.Bar LeanK6.TraceBounds.AntipodeTrace Unpack
open DiskBraids DiskBraids.Cable Harmonic

theorem split_period {G E D : Type*} [Group G] [AddCommGroup E] [Module ℂ E]
    [AddCommGroup D] [Module ℂ D]
    (p : Period ℂ G E) (j : D →ₗ[ℂ] E) (π : E →ₗ[ℂ] D)
    (left : ∀ x, π (j x) = x)
    (parallel : ∀ g x, j (π (p.T g x)) = p.T g (j (π x))) :
    ∃ d : Period ℂ G D,
      (∀ g x, j (d.T g x) = p.T g (j x)) ∧ (∀ g x, π (p.T g x) = d.T g (π x)) ∧
      (∀ g, d.b g = π (p.b g)) := by
  have hj : Function.Injective j := Function.LeftInverse.injective (f := j) (g := π) left
  let a (g : G) := π.comp ((p.T g).comp j)
  have flat (g : G) (x : D) : j (a g x) = p.T g (j x) := by
    change j (π (p.T g (j x))) = _
    rw [parallel,left]
  let ρ : G →* Module.End ℂ D := {
    toFun := a
    map_one' := by
      apply LinearMap.ext
      intro x
      apply hj
      rw [flat, map_one, one_apply_eq_self, one_apply_eq_self]
    map_mul' := by
      intro g h
      apply LinearMap.ext
      intro x
      apply hj
      rw [flat, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, flat, flat] }
  have eq (g : G) (x : E) : π (p.T g x) = a g (π x) := by
    apply hj
    rw [parallel,flat]
  refine ⟨⟨ρ,fun g => π (p.b g),?_⟩,flat,eq,fun _ => rfl⟩
  intro g h
  rw [p.cross,map_add,eq]
  rfl

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J] [IsSemisimpleRing J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  {h : Theory} (M : TwistedSpheres h r) (sem : Semisimple (u.T.comp D.disk))
  {m : ℕ} (hm : 2 ≤ m) (μ : Integral ℂ J)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (hC : ∀ i, (C i).act T.curl = 1)
local notation "hit" => hits C T m (tally p)
variable {D M hm μ}
include sem hs hC

theorem disk_harmonic {w : M.X m → M.X m → Dual ℂ (pieces C T m).total}
    (hw : Descent D M hm μ w) {i : (pieces C T m).index} (hi : hit i) :
    ∃ (ρ : Twisted m r →* Module.End ℂ (Dual ℂ (LinearMap.range (quotientMap C T m i))))
      (a : H1 ρ), Semisimple ρ ∧
      (∀ (c : Arrival C T p m i) g η, uncutMap (quotientMap C T m i) (ρ g η) =
        (restriction D c hi).T g (uncutMap (quotientMap C T m i) η)) ∧
      ∀ x y z, h.form (M.str m hm) ρ a x y z = w x y z.val := by
  have := fiber_finite (C := C) (T := T) (p := p) m hi
  let c := anchorOf (C := C) (T := T) (p := p) m hi
  let q := (restriction D c hi).period
  let j := uncutMap (quotientMap C T m i)
  have hj : Function.Injective j := uncutMap_injective _
  have hq : Semisimple q.T := restriction_semisimple D M sem hm c hi
  let π := (block_section C T m i).dualMap
  have left : ∀ x, π (j x) = x := by
    intro x
    apply LinearMap.ext
    intro z
    exact congrArg x (block_right C T m i z)
  obtain ⟨d,flat,eq,bd⟩ := split_period q j π left (dual_flat D c hi hs hC)
  have ss : Semisimple d.T := semisimple_sub hq j hj flat
  refine ⟨d.T,cls d,ss,fun c' g η => ?_,fun x y z => ?_⟩
  · obtain ⟨k⟩ := restriction_compare D c' c hi
    exact (flat g η).trans (k.intertwines (surj_fiber D c hi) g (j η))
  · have e := form_prism h (M.str m hm) q d π eq 0
      (fun g => by rw [bd,map_zero,sub_zero,add_zero]) hq ss x y
    let v := (w x y).comp (LinearMap.range (quotientMap C T m i)).subtype
    have ev : h.form (M.str m hm) q.T (cls q) x y = j v :=
      LinearMap.ext fun z => (hw.pull i hi c x y z).symm
    rw [e,ev,left]
    rfl

variable (D M hm μ)

theorem lemma_4_2 :
    ∃ w : M.X m → M.X m → Dual ℂ (pieces C T m).total,
      Descent D M hm μ w ∧ (∀ w', Descent D M hm μ w' → w' = w) ∧
      ∀ i (hi : hit i),
        ∃ (ρ : Twisted m r →* Module.End ℂ (Dual ℂ (LinearMap.range (quotientMap C T m i))))
          (a : H1 ρ), Semisimple ρ ∧
          (∀ (c : Arrival C T p m i) g η, uncutMap (quotientMap C T m i) (ρ g η) =
            (restriction D c hi).T g (uncutMap (quotientMap C T m i) η)) ∧
          ∀ x y z, h.form (M.str m hm) ρ a x y z = w x y z.val := by
  obtain ⟨w,hw⟩ := exists_descent D M sem hm μ
  exact ⟨w,hw,fun _ h => h.unique sem hw,fun i hi => disk_harmonic sem hs hC hw hi⟩

end LeanK6.Divisibility.BoundaryRigidity.Disks
