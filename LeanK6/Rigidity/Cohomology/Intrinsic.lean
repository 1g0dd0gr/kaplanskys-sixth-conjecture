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

public import LeanK6.Rigidity.Cohomology.Depth
public import LeanK6.Rigidity.Cohomology.Reparam
public import LeanK6.Rigidity.Cohomology.Geometry.MerAccess

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Finite local monodromy at infinity is intrinsic. Near each boundary
point we can require finite monodromy on the intersection of an open
neighborhood with the original variety. This is equivalent to joint
finiteness in any system of normal-crossing charts. For the converse,
shrink the meridians simultaneously into such a neighborhood.
-/

noncomputable section

namespace LeanK6.PeriodMaps.Sphere.Geo.SNC

open LeanK6.PeriodMaps.Atlas PathClasses
open Set Metric Topology
open scoped Classical

set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 2000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false

variable {X Y V : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup V] [Module ℂ V] {I : Type*}
  (j : C(X, Y)) (D : Atlas.Charts X (V ≃ₗ[ℂ] V) I)

def punctured (U : Set Y) : C(↥(j ⁻¹' U), X) :=
  ⟨Subtype.val, continuous_subtypeVal⟩

/-- On a small punctured neighborhood, at every basepoint, the
image of the whole local fundamental group is finite. -/
def FiniteAtBoundary : Prop :=
  ∀ y : ↥((Set.range j)ᶜ), ∃ U : Set Y, IsOpen U ∧ y.val ∈ U ∧
    ∀ x, (Set.range ((D.pullback (punctured j U)).holonomy x)).Finite

namespace LocalImage

variable {j}

theorem changeBasepoint {Z : Type*} [TopologicalSpace Z] [PathConnectedSpace Z]
    {G : Type*} [Group G] (B : Atlas.Charts Z G I) (z : Z)
    (h : (Set.range (B.holonomy z)).Finite) (w : Z) :
    (Set.range (B.holonomy w)).Finite := by
  obtain ⟨s⟩ := PathConnectedSpace.joined w z
  apply (h.image (fun a => B.T s * a * (B.T s)⁻¹)).subset
  rintro _ ⟨g, rfl⟩
  obtain ⟨g, rfl⟩ := (PointCollisions.back s).surjective g
  obtain ⟨p, rfl⟩ := PathClasses.onto g
  rw [PointCollisions.back_loop]
  exact ⟨_, ⟨loop p, rfl⟩, (B.stem_holonomy s p).symm⟩

theorem finite_pullback {Z : Type*} [TopologicalSpace Z] {G : Type*} [Group G]
    (B : Atlas.Charts X G I) (f : C(Z, X)) (h : ∀ x, (Set.range (B.holonomy x)).Finite)
    (z : Z) : (Set.range ((B.pullback f).holonomy z)).Finite := by
  apply (h (f z)).subset
  rintro _ ⟨a, rfl⟩
  exact ⟨_, (B.pullback_holonomy f z a).symm⟩

theorem order_of_local {Z : Type*} [TopologicalSpace Z] (U : Set Y)
    (h : ∀ x, (Set.range ((D.pullback (punctured j U)).holonomy x)).Finite)
    (f : C(Z, X)) (z : Z) (p : Path z z) (hp : ∀ t, j (f (p t)) ∈ U) :
    IsOfFinOrder ((D.pullback f).holonomy z (loop p)) := by
  have hz : j (f z) ∈ U := by simpa only [p.source] using hp 0
  let u : ↥(j ⁻¹' U) := ⟨f z, hz⟩
  let q : Path u u :=
    ⟨⟨fun t => ⟨f (p t), hp t⟩, (f.continuous.comp p.continuous).subtype_mk _⟩,
      Subtype.ext (congrArg f p.source), Subtype.ext (congrArg f p.target)⟩
  obtain ⟨n, hn, e⟩ := finite_exponent _ (h u)
  specialize e (loop q)
  rw [D.pullback_holonomy] at e
  rw [D.pullback_holonomy]
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, e⟩

variable {J : Type} [Fintype J] [Nonempty J]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (P : Patch J F j)

theorem finite_on_patch (inj : Function.Injective j)
    (h : (Set.range ((D.pullback P.part).holonomy (middle J, 0))).Finite) :
    ∀ x, (Set.range ((D.pullback (punctured j (Set.range P.whole))).holonomy x)).Finite := by
  letI := poly_path J
  let f := punctured j (Set.range P.whole)
  have hf (z : ↥(j ⁻¹' Set.range P.whole)) : j (f z) ∈ Set.range P.whole := z.property
  let g := Depth.coords P inj f hf
  have e : P.part.comp g = f := ContinuousMap.ext (Depth.part_coords P inj f hf)
  change ∀ x, (Set.range ((D.pullback f).holonomy x)).Finite
  rw [← e]
  exact finite_pullback (D.pullback P.part) g (changeBasepoint _ _ h)

theorem meridian_size (a : Poly J true) (i k : J) (t : unitInterval) :
    ‖((meridian a i t) k).val‖ = ‖(a k).val‖ := by
  change ‖(sideLoop a i k t).val‖ = _
  by_cases h : k = i
  · rw [sideLoop, ite_eq_left h]
    change ‖(circularEmbed (a k) (angular t)).val‖ = _
    rw [circularEmbed_val, norm_mul, Circle.norm_coe, mul_one]
  · rw [sideLoop, ite_eq_right h]
    rfl

abbrev origin (J : Type) (F : Type) [Zero F] : Poly J false × F :=
  (fun _ => ⟨0, by simp [window]⟩, 0)

theorem small_meridians (O : Set (Poly J false × F)) (op : IsOpen O)
    (hz : origin J F ∈ O) :
    ∃ a : Poly J true, ∀ (i : J) (t : unitInterval),
      tangentForget J (meridian a i t, (0 : F)) ∈ O := by
  obtain ⟨B⟩ := Depth.box_exists (origin J F) O op hz
  let a : Poly J true := fun _ => ⟨(B.ε : ℂ) * half.val, (B.scaled_small half).trans_le B.small,
    fun _ => mul_ne_zero (Complex.ofReal_ne_zero.mpr B.pos.ne') (half.property.2 rfl)⟩
  refine ⟨a, fun i t => ?_⟩
  have h : ambient J F (tangentForget J (meridian a i t, (0 : F))) ∈
      ball (ambient J F (origin J F)) B.ε := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_pi_lt_iff B.pos]
    refine ⟨fun k => ?_, ?_⟩
    · change dist ((meridian a i t) k).val 0 < B.ε
      rw [dist_zero_right, meridian_size]
      exact B.scaled_small half
    · change dist (0 : F) 0 < B.ε
      simpa only [dist_self] using B.pos
  obtain ⟨z, hz, e⟩ := B.inside h
  exact (ambient_isOpenEmbedding J F).injective e ▸ hz

theorem finite_from_patch (U : Set Y) (op : IsOpen U) (hz : P.whole (origin J F) ∈ U)
    (h : ∀ x, (Set.range ((D.pullback (punctured j U)).holonomy x)).Finite) :
    (Set.range ((D.pullback P.part).holonomy (middle J, 0))).Finite := by
  letI := poly_path J
  obtain ⟨a, ha⟩ := small_meridians (P.whole ⁻¹' U) (op.preimage P.whole.continuous) hz
  let f := (atZ (0 : F) : C(Poly J true, Poly J true × F))
  let ρ := (D.pullback P.part).holonomy (a, 0)
  let g := (push f.continuous a).comp (polyWind a).toMonoidHom
  have finite : (Set.range (ρ.comp g)).Finite := by
    apply wind_finite
    intro i
    change IsOfFinOrder (ρ (push f.continuous a (polyWind a (Latitude.Torus.axis i))))
    rw [polyWind_axis]
    refine order_of_local D U h P.part (a, 0) ((meridian a i).map f.continuous) ?_
    intro t
    rw [← P.square]
    exact ha i t
  refine changeBasepoint (D.pullback P.part) (a, 0) ?_ (middle J, 0)
  have onto : Function.Surjective g := (atZ_onto a (0 : F)).comp (polyWind a).surjective
  apply finite.subset
  rintro _ ⟨b, rfl⟩
  obtain ⟨x, rfl⟩ := onto b
  exact ⟨x, rfl⟩

end LocalImage

variable {j} {d : ℕ} (A : Boundary j d)

theorem Boundary.joint_intrinsic : A.JointFinite D ↔ FiniteAtBoundary j D := by
  constructor
  · intro h y
    letI : Nonempty (Fin (A.count y)) := Fin.pos_iff_nonempty.mp (A.pos y)
    exact ⟨Set.range (A.patch y).whole, (A.patch y).full.isOpen_range, ⟨_, A.center y⟩,
      LocalImage.finite_on_patch D (A.patch y) A.emb.injective (h y)⟩
  · intro h y
    letI : Nonempty (Fin (A.count y)) := Fin.pos_iff_nonempty.mp (A.pos y)
    obtain ⟨U, op, hy, fin⟩ := h y
    exact LocalImage.finite_from_patch D (A.patch y) U op ((A.center y).symm ▸ hy) fin

end LeanK6.PeriodMaps.Sphere.Geo.SNC
