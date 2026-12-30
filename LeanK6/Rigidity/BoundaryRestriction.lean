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

public import LeanK6.Moduli.MapsOfSlices
public import LeanK6.Moduli.Stacks.Orbifolds.BasedPath
public import LeanK6.ColoredSpheres.Cabling.OrderedMarkings
public import LeanK6.Rigidity.SphereActions.Stacks
public import LeanK6.Rigidity.PeriodMaps.OrderedPrimitives
public import LeanK6.Rigidity.PeriodMaps.Projected

@[expose] public section

/-!
# Lemma 4.2, Lemma 4.3 and Proposition 4.4

The class of §4.2 is given by a cocycle u of the group of the colored sphere with
values in the dual of the block Hom(1, X_{p_1} ⋯ X_{p_n}). `BraidRelations` and `DiskLaw`
say that the color-preserving braids and the motions of the ordered markings act by the
braiding, and `braidPeriodLaw` and `diskPeriodLaw` prove this for the groups Γ_α[r] of
the paper. The spheres X_t, t = m+1, have m marks in a disk and one mark outside it; `M.X m`
is the universal cover, `Twisted m r` its group, and `h.form` is the canonical harmonic
representative of a class, recorded by its integrals between two points of the cover.
-/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6200

namespace LeanK6.Statements.Boundary
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon Atlas
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.TraceBounds.AntipodeTrace
open DiskBraids DiskBraids.Cable Harmonic Unpack
open scoped unitInterval TensorProduct

section Forms
variable {A : Cover} (h : Theory) (s : h.Str A)
  {E D : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]

/-- Naturality of the canonical representatives for a flat map and a change of the base path. -/
theorem form_prism (p : Period ℂ A.group E) (q : Period ℂ A.group D) (v : E →ₗ[ℂ] D)
    (eq : ∀ g z, v (p.T g z) = q.T g (v z)) (t : D)
    (offset : ∀ g, q.b g = v (p.b g) + (t - q.T g t))
    (hp : Semisimple p.T) (hq : Semisimple q.T) (x y : A.space) :
    h.form s q.T (cls q) x y = v (h.form s p.T (cls p) x y) := by
  exact Slices.lemma_4_1_flat h s p.T q.T v eq hp hq (cls p) (cls q)
    (prism_linear p q v eq t offset) x y

/-- A stable subspace of a semisimple local system is semisimple. -/
theorem semisimple_sub {G : Type*} [Group G] {ρ : G →* Module.End ℂ E} {τ : G →* Module.End ℂ D}
    (h : Semisimple ρ) (j : D →ₗ[ℂ] E) (hj : Function.Injective j)
    (eq : ∀ g x, j (τ g x) = ρ g (j x)) : Semisimple τ := by
  intro W hW
  obtain ⟨U,c,hU⟩ := h (W.map j) (by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨τ g x,hW g x hx,eq g x⟩)
  refine ⟨U.comap j,⟨?_,?_⟩,fun g x hx => ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    exact hj ((Submodule.disjoint_def.mp c.disjoint (j x) ⟨x,hx,rfl⟩ hx').trans (map_zero j).symm)
  · rw [codisjoint_iff,eq_top_iff]
    intro x _
    obtain ⟨_,⟨w,hw,rfl⟩,v,hv,e⟩ := Submodule.mem_sup.mp
      (c.sup_eq_top.symm ▸ Submodule.mem_top : j x ∈ W.map j ⊔ U)
    refine Submodule.mem_sup.mpr ⟨w,hw,x-w,?_,add_sub_cancel w x⟩
    change j (x-w) ∈ U
    rw [map_sub,← e,add_sub_cancel_left]
    exact hv
  · change j (τ g x) ∈ U
    rw [eq]
    exact hU g _ hx
end Forms

/-- A flat subspace of a semisimple local system has an equivariant
retraction. Projecting the cocycle gives the period of the summand. -/
theorem flat_projection {G E D : Type*} [Group G] [AddCommGroup E] [Module ℂ E]
    [AddCommGroup D] [Module ℂ D]
    (p : Period ℂ G E) (j : D →ₗ[ℂ] E) (hj : Function.Injective j) (hp : Semisimple p.T)
    (stable : ∀ g x, x ∈ LinearMap.range j → p.T g x ∈ LinearMap.range j) :
    ∃ (d : Period ℂ G D) (π : E →ₗ[ℂ] D), (∀ x, π (j x) = x) ∧
      (∀ g x, j (d.T g x) = p.T g (j x)) ∧ (∀ g x, π (p.T g x) = d.T g (π x)) ∧
      (∀ g, d.b g = π (p.b g)) := by
  obtain ⟨l, hl⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  obtain ⟨U,c,hU⟩ := hp _ stable
  let π := l.comp (Submodule.projection _ _ c)
  have left (x : D) : π (j x) = x := by
    unfold π
    rw [LinearMap.comp_apply, Submodule.projection_apply_of_mem_left c
      (LinearMap.mem_range_self j x), ← LinearMap.comp_apply l, hl]
    rfl
  have right (x : E) (hx : x ∈ U) : π x = 0 := by
    change l (Submodule.projection _ _ c x) = 0
    rw [(Submodule.projection_apply_eq_zero_iff c).mpr hx,map_zero]
  let a (g : G) := π.comp ((p.T g).comp j)
  have flat (g : G) (x : D) : j (a g x) = p.T g (j x) := by
    obtain ⟨y,hy⟩ := stable g _ (LinearMap.mem_range_self j x)
    change j (π (p.T g (j x))) = _
    rw [← hy,left]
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
    obtain ⟨_,⟨y,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp
      (show x ∈ LinearMap.range j ⊔ U by rw [c.sup_eq_top]; exact Submodule.mem_top)
    rw [map_add,map_add,map_add,← flat,left,left,right z hz,right _ (hU g z hz),add_zero,add_zero]
  refine ⟨⟨ρ,fun g => π (p.b g),?_⟩,π,left,flat,eq,fun _ => rfl⟩
  intro g h
  rw [p.cross,map_add,eq]
  rfl

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  {h : Theory} (M : TwistedSpheres h r) (sem : Semisimple (u.T.comp D.disk))

section Restriction
variable {m : ℕ} (hm : 2 ≤ m)

local notation "W" => fun i => invSpace (Action.src (multiAction C T m) i)
local notation "hit" => hits C T m (tally p)

/-- The restriction of the class to the sphere X_{m+1} whose marks carry the lists i.
The arrival c is the choice of the complementary disks and of the ordered markings
in the lists: a motion of the markings from the lists i to the word p. -/
def restriction {i : (pieces C T m).index} (c : Arrival C T p m i) (hi : hit i) :
    BasedRestriction u (Twisted m r) (Dual ℂ (W i)) :=
  let f := (D.at c.braid).comp (wordBand m hi)
  { f := f
    T := conjRep c.fiber.dualMap (u.T.comp f)
    fiber := c.fiber.toLinearMap.dualMap
    flat := fun g x => conjRep_flat c.fiber.dualMap (u.T.comp f) g x }

/-- The canonical harmonic form f_d^* ω, by its integrals from y to x. -/
def restrictedForm {i : (pieces C T m).index} (c : Arrival C T p m i) (hi : hit i)
    (x y : M.X m) : Dual ℂ (W i) :=
  h.form (M.str m hm) (restriction D c hi).T (cls (restriction D c hi).period) x y

include M sem hm in
theorem restriction_pull_semisimple {i : (pieces C T m).index} (c : Arrival C T p m i) (hi : hit i) :
    Semisimple (u.T.comp (restriction D c hi).f) := by
  have last : cut C T m i m ≤ p.length-1 := by
    have h₁ := cut_lt C T m i hi.1 m (m+1) (by omega) le_rfl
    rw [cut_last,hit_length m hi] at h₁
    omega
  exact semisimple_at D M m sem hm (word_cuts C T hi.1 (hit_length m hi)) last c.braid

include M sem hm in
theorem restriction_semisimple {i : (pieces C T m).index} (c : Arrival C T p m i) (hi : hit i) :
    Semisimple (restriction D c hi).T := by
  exact (restriction_pull_semisimple D M sem hm c hi).transport
    c.fiber.dualMap fun g x => conjRep_flat c.fiber.dualMap
      (u.T.comp ((D.at c.braid).comp (wordBand m hi))) g x

/-- Two choices of the complementary disks and the markings differ by a disk braid. -/
theorem restriction_compare {i : (pieces C T m).index} (c c' : Arrival C T p m i) (hi : hit i) :
    Nonempty (Canonical.Comparison (restriction D c hi) (restriction D c' hi)
      (MonoidHom.id (Twisted m r)) (LinearMap.id)) := by
  obtain ⟨v,g,hv,hg,eq⟩ := c.joined c' (LinearEquiv.refl ℂ _) ((pieces C T m).stay i)
  refine ⟨{ path := law.push g⁻¹, loops := fun x => ?_, parallel := fun η => ?_ }⟩
  · obtain ⟨e,hb⟩ := track_blocks C T m i i p.length v hv (hit_length m hi)
    refine D.cylinder (wordBand m hi) (wordBand m hi) (MonoidHom.id _)
      (fun d x => ?_) g hg x
    have h₁ := DFunLike.congr_fun (Blockwise.band (r := r)
      (Blockwise.mono hb) (word_cuts C T hi.1 (hit_length m hi))) x
    exact congrArg (D.at d) h₁
  · change c.fiber.toLinearMap.dualMap (u.T (law.push g⁻¹) η) = c'.fiber.toLinearMap.dualMap η
    rw [law.read]
    apply LinearMap.ext
    intro x
    change η (artinOf C T p (g⁻¹)⁻¹ (c.fiber x)) = η (c'.fiber x)
    rw [inv_inv,eq]
    rfl

theorem surj_fiber {i : (pieces C T m).index} (c : Arrival C T p m i) (hi : hit i) :
    Function.Surjective (restriction D c hi).fiber :=
  LinearMap.dualMap_surjective_of_injective c.fiber.injective

include sem in
/-- The restricted form does not depend on the complementary choices and the assignment
of the markings to the lists. -/
theorem restrictedForm_eq {i : (pieces C T m).index} (c c' : Arrival C T p m i) (hi : hit i)
    (x y : M.X m) : restrictedForm D M hm c hi x y = restrictedForm D M hm c' hi x y := by
  have := fiber_finite (C := C) (T := T) (p := p) m hi
  obtain ⟨k⟩ := restriction_compare D c c' hi
  exact LeanK6.Divisibility.Orbifold.Point.comparison_form h (M.str m hm) k
    (restriction_pull_semisimple D M sem hm c hi) (restriction_pull_semisimple D M sem hm c' hi)
    (restriction_semisimple D M sem hm c hi) (restriction_semisimple D M sem hm c' hi) x y

/-- The quotient map p : Hom(1, U_1 ⊗ ⋯ ⊗ U_t) → Hom(1, B ⊗ ⋯ ⊗ B), where
`(pieces C T m).total` is the tensor power of B with t = m+1 factors. Its image is
Hom(1, B_{β_1} ⊗ ⋯ ⊗ B_{β_t}), where β_j is the content of the j-th list of i. -/
def quotientMap (C : ι → Label ℂ J) (T : Crossing ℂ J) (m : ℕ) (i : (pieces C T m).index) :
    invSpace (Action.src (multiAction C T m) i) →ₗ[ℂ] (pieces C T m).total :=
  ((pieces C T m).q i).comp (invSpace (Action.src (multiAction C T m) i)).subtype

variable (μ : Integral ℂ J)

/-- The form ω̄ on X_{m+1} with values in the dual of the quotient blocks. A functional on
Hom(1, B ⊗ ⋯ ⊗ B) is extended by the Haar projection, and it is zero on the components
which do not belong to a splitting of the content of p into nonempty contents. -/
structure Descent (w : M.X m → M.X m → Dual ℂ (pieces C T m).total) : Prop where
  haar : ∀ x y, (w x y).comp ((multiAction C T m).dst μ.e) = w x y
  other : ∀ i, ¬hit i → ∀ x y z, w x y (quotientMap C T m i z) = 0
  pull : ∀ i (hi : hit i) (c : Arrival C T p m i) x y z,
    w x y (quotientMap C T m i z) = restrictedForm D M hm c hi x y z

/-- All the restrictions with base point y. -/
def allRows (y : M.X m) : TrackRows law m (Twisted m r) (M.X m) :=
  wordRows D M m hm (MulEquiv.refl _) id y sem

theorem allRows_hit (y : M.X m) {i : (pieces C T m).index} (hi : hit i) :
    (allRows D M sem hm y).b i = restriction D (anchorOf m hi) hi := by
  change (rowAt D M m hm (MulEquiv.refl _) id y i).b = _
  rw [show rowAt D M m hm (MulEquiv.refl _) id y i = Row.active D M m hm (MulEquiv.refl _) id y hi
    from dite_eq_left hi]
  rfl

theorem allRows_value (x y : M.X m) {i : (pieces C T m).index} (hi : hit i) :
    (allRows D M sem hm y).rows.primitive.values x i =
      restrictedForm D M hm (anchorOf m hi) hi x y := by
  change (rowAt D M m hm (MulEquiv.refl _) id y i).L
    (cls (rowAt D M m hm (MulEquiv.refl _) id y i).b.period) x = _
  rw [show rowAt D M m hm (MulEquiv.refl _) id y i = Row.active D M m hm (MulEquiv.refl _) id y hi
    from dite_eq_left hi]
  rfl

theorem allRows_zero (x y : M.X m) {i : (pieces C T m).index} (hi : ¬hit i) :
    (allRows D M sem hm y).rows.primitive.values x i = 0 := by
  change (rowAt D M m hm (MulEquiv.refl _) id y i).L
    (cls (rowAt D M m hm (MulEquiv.refl _) id y i).b.period) x = _
  rw [rowAt_idle D M m hm (MulEquiv.refl _) id y hi]
  rfl

include sem in
theorem restrictedForm_moves {i j : (pieces C T m).index}
    (f : (pieces C T m).leaf i ≃ₗ[ℂ] (pieces C T m).leaf j)
    (hf : f ∈ (pieces C T m).moves i j) (hi : hit i) (hj : hit j) (x y : M.X m) :
    restrictedForm D M hm (anchorOf m hi) hi x y =
      dualMove (multiAction C T m) f hf (restrictedForm D M hm (anchorOf m hj) hj x y) := by
  have := fiber_finite (C := C) (T := T) (p := p) m hi
  have := fiber_finite (C := C) (T := T) (p := p) m hj
  have hpath := (allRows D M sem hm y).prism f hf hi
  rw [allRows_hit D M sem hm y hi,allRows_hit D M sem hm y hj] at hpath
  obtain ⟨k⟩ := hpath
  exact LeanK6.Divisibility.Orbifold.Point.comparison_form h (M.str m hm) k
    (restriction_pull_semisimple D M sem hm _ hi) (restriction_pull_semisimple D M sem hm _ hj)
    (restriction_semisimple D M sem hm _ hi) (restriction_semisimple D M sem hm _ hj) x y

theorem disk_compatible (x y : M.X m) :
    follows (pieces C T m) (multiAction C T m).src (multiAction C T m).moves
      ((allRows D M sem hm y).rows.primitive.values x) := by
  intro i j f hf z
  have e := hits_move C T m (tally p) hf
  by_cases hi : hit i
  · have hj := e.mp hi
    rw [allRows_value D M sem hm x y hi,allRows_value D M sem hm x y hj,
      restrictedForm_moves D M sem hm f hf hi hj x y]
    rfl
  · rw [allRows_zero D M sem hm x y hi,allRows_zero D M sem hm x y (mt e.mpr hi)]
    rfl

theorem disk_factorization (x y : M.X m) :
    ∃! g : Dual ℂ (pieces C T m).total, g.comp ((multiAction C T m).dst μ.e) = g ∧
      ∀ i (z : W i), g ((pieces C T m).q i z.val) =
        (allRows D M sem hm y).rows.primitive.values x i z :=
  Family.descend C T m μ _ (disk_compatible D M sem hm x y)

include sem in
theorem exists_descent : ∃ w, Descent D M hm μ w := by
  let w (x y : M.X m) := (disk_factorization D M sem hm μ x y).choose
  have hw (x y : M.X m) :=
    (disk_factorization D M sem hm μ x y).choose_spec.1
  refine ⟨w,fun x y => (hw x y).1,fun i hi x y z => ?_,fun i hi c x y z => ?_⟩
  · refine ((hw x y).2 i z).trans ?_
    rw [allRows_zero D M sem hm x y hi]
    rfl
  · refine ((hw x y).2 i z).trans ?_
    rw [allRows_value D M sem hm x y hi,restrictedForm_eq D M sem hm _ c hi]

variable {D M hm μ}

include sem in
theorem Descent.unique {w w' : M.X m → M.X m → Dual ℂ (pieces C T m).total}
    (hw : Descent D M hm μ w) (hw' : Descent D M hm μ w') : w = w' := by
  funext x y
  have key {v} (hv : Descent D M hm μ v) : ∀ i z, v x y ((pieces C T m).q i z.val) =
      (allRows D M sem hm y).rows.primitive.values x i z := by
    intro i z
    by_cases hi : hits C T m (tally p) i
    · rw [allRows_value D M sem hm x y hi]
      exact hv.pull i hi _ x y z
    · rw [allRows_zero D M sem hm x y hi]
      exact hv.other i hi x y z
  exact (disk_factorization D M sem hm μ x y).unique
    ⟨hw.haar x y,key hw⟩ ⟨hw'.haar x y,key hw'⟩

include sem in
/-- The dual of the quotient block is a flat subsystem. -/
theorem quotient_stable (hm : 2 ≤ m) (μ : Integral ℂ J) {i : (pieces C T m).index} (hi : hit i)
    (c : Arrival C T p m i) (g : Twisted m r) (y : M.X m)
    (η : Dual ℂ (invSpace (Action.src (multiAction C T m) i)))
    (hη : η ∈ LinearMap.range (uncutMap (quotientMap C T m i))) :
    (restriction D c hi).T g η ∈ LinearMap.range (uncutMap (quotientMap C T m i)) := by
  have same : (restriction D c hi).T g η = ((allRows D M sem hm y).b i).T g η := by
    rw [allRows_hit D M sem hm y hi]
    obtain ⟨k⟩ := restriction_compare D c (anchorOf m hi) hi
    exact (k.intertwines (surj_fiber D _ hi) g η).symm
  rw [same]
  obtain ⟨φ,rfl⟩ := hη
  obtain ⟨ψ,rfl⟩ := uncutMap_ext _ φ
  rw [uncutMap_full]
  let R := (allRows D M sem hm y).rows
  have fol : follows (pieces C T m) (multiAction C T m).src (multiAction C T m).moves
      (fun j => (R.a j).T g (ψ.comp (quotientMap C T m j))) := by
    intro j l f hf x
    have e := R.flat f hf g (ψ.comp (quotientMap C T m l))
    have q : dualMove (multiAction C T m) f hf (ψ.comp (quotientMap C T m l)) =
        ψ.comp (quotientMap C T m j) := by
      apply LinearMap.ext
      intro z
      exact congrArg ψ ((pieces C T m).pass hf z.val)
    rw [q] at e
    exact LinearMap.congr_fun e x
  obtain ⟨Ψ,⟨-,h⟩,-⟩ := descend C T m μ _ fol
  have e : (R.a i).T g (ψ.comp (quotientMap C T m i)) = Ψ.comp (quotientMap C T m i) :=
    LinearMap.ext fun z => (h i z).symm
  change (R.a i).T g _ ∈ _
  rw [e]
  exact uncutMap_mem _ Ψ

include sem in
/-- The descended form is harmonic: on each quotient block it is the canonical representative of
a class with coefficients in a semisimple local system, the dual of the quotient system. -/
theorem Descent.harmonic {w : M.X m → M.X m → Dual ℂ (pieces C T m).total}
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
  obtain ⟨y₀⟩ := M.exists_point m hm
  obtain ⟨d,π,left,flat,eq,bd⟩ := flat_projection q j hj hq
    (fun g x hx => quotient_stable sem hm μ hi c g y₀ x hx)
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

include sem in
/-- **Lemma 4.2** (m = t-1; t = 4, 5 are the cases of the text). There is a unique harmonic
one-form ω̄ on X_t with values in the dual of the quotient system such that f_d^* ω = p^∨ ω̄ for
all lists i, and all choices c of the complementary disks and of the assignment of the
ordered markings to the lists. -/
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
  exact ⟨w,hw,fun _ h => h.unique sem hw,fun i hi => hw.harmonic sem hi⟩

variable {D M hm μ}

include sem in
/-- A functional with the values of ω̄ between two points is the value of ω̄. -/
theorem Descent.eq_of {w : M.X m → M.X m → Dual ℂ (pieces C T m).total}
    (hw : Descent D M hm μ w) (x y : M.X m) (ξ : Dual ℂ (pieces C T m).total)
    (haar : ξ.comp ((multiAction C T m).dst μ.e) = ξ)
    (other : ∀ i, ¬hit i → ∀ z, ξ (quotientMap C T m i z) = 0)
    (pull : ∀ i (hi : hit i) z, ξ (quotientMap C T m i z) =
      restrictedForm D M hm (anchorOf m hi) hi x y z) : ξ = w x y := by
  refine (disk_factorization D M sem hm μ x y).unique
    ⟨haar,fun i z => ?_⟩ ⟨hw.haar x y,fun i z => ?_⟩
  all_goals
    by_cases hi : hits C T m (tally p) i
    · rw [allRows_value D M sem hm x y hi]
      first | exact pull i hi z | exact hw.pull i hi _ x y z
    · rw [allRows_zero D M sem hm x y hi]
      first | exact other i hi z | exact hw.other i hi x y z

end Restriction

end LeanK6.Statements.Boundary
end
