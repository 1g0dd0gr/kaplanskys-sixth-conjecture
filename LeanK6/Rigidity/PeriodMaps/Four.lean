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

public import LeanK6.Rigidity.PeriodMaps.Monodromy
public import LeanK6.Rigidity.PeriodMaps.DiskDescent
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# Four ordered points and the marking rotations

The punctured sphere has two independent peripheral loops. Imposing
the r-th power relations at zero, one and infinity gives the triangle
presentation. The four frame rotations commute. The product of the three
chosen lifts may be any prescribed marking element δ. A surjection from
this presentation to the geometric group respecting the chosen lifts
suffices for the H¹ test.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Four

abbrev Root (r : ℕ) := Multiplicative (ZMod r)
abbrev Frames (r n : ℕ) := Fin n → Root r

variable (r : ℕ)

theorem root_power (z : Root r) : z ^ r = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rfl

theorem frame_power {n : ℕ} (z : Frames r n) : z ^ r = 1 := by
  funext i
  rw [Pi.pow_apply, root_power]
  rfl

def turn {n : ℕ} (i : Fin n) : Frames r n :=
  Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod r))

/-- Independent single turns generate the full rotation subgroup. -/
theorem turns_generate [NeZero r] (n : ℕ) :
    Subgroup.closure (Set.range (turn r (n := n))) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have h : (∏ i : Fin n, turn r i ^ (z i).toAdd.val) = z := by
    funext j
    rw [Finset.prod_apply, Finset.prod_eq_single j]
    · rw [Pi.pow_apply, turn, Pi.mulSingle_eq_same, ← ofAdd_nsmul,
        nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      rfl
    · intro i _ h
      rw [Pi.pow_apply, turn, Pi.mulSingle_eq_of_ne (Ne.symm h), one_pow]
    · simp
  rw [← h]
  apply Subgroup.prod_mem
  intro i _
  exact Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) _

/-- The three orbifold relations, with infinity eliminated. -/
def relations : Set (FreeGroup Bool) :=
  {FreeGroup.of false ^ r, FreeGroup.of true ^ r,
    (FreeGroup.of false * FreeGroup.of true) ^ r}

abbrev Triangle := PresentedGroup (relations r)

def a : Triangle r := PresentedGroup.of false
def b : Triangle r := PresentedGroup.of true

theorem a_power : a r ^ r = 1 := by
  have h := PresentedGroup.one_of_mem
    (show FreeGroup.of false ^ r ∈ relations r by simp [relations])
  rw [map_pow] at h
  exact h

theorem b_power : b r ^ r = 1 := by
  have h := PresentedGroup.one_of_mem
    (show FreeGroup.of true ^ r ∈ relations r by simp [relations])
  rw [map_pow] at h
  exact h

theorem ab_power : (a r * b r) ^ r = 1 := by
  have h := PresentedGroup.one_of_mem
    (show (FreeGroup.of false * FreeGroup.of true) ^ r ∈ relations r by simp [relations])
  rw [map_pow, map_mul] at h
  exact h

/-- The universal property for two targets satisfying the three relations
gives the identification at the endpoints. -/
theorem triangle_lift {G : Type*} [Group G] (x y : G)
    (hx : x ^ r = 1) (hy : y ^ r = 1) (hxy : (x*y) ^ r = 1) :
    ∃! f : Triangle r →* G, f (a r) = x ∧ f (b r) = y := by
  let g : Bool → G := fun i => if i then y else x
  have h : ∀ z ∈ relations r, FreeGroup.lift g z = 1 := by
    intro z hz
    simp only [relations, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl <;> simp [g,hx,hy,hxy]
  let φ := PresentedGroup.toGroup h
  refine ⟨φ, ⟨PresentedGroup.toGroup.of h, PresentedGroup.toGroup.of h⟩, ?_⟩
  intro f hf
  apply PresentedGroup.ext
  intro i
  cases i
  · exact hf.1.trans (PresentedGroup.toGroup.of (x := false) h).symm
  · exact hf.2.trans (PresentedGroup.toGroup.of (x := true) h).symm

abbrev Framed := Triangle r × Frames r 4

def zero : Framed r := (a r,1)
def one : Framed r := (b r,1)
def infinity (δ : Frames r 4) : Framed r := ((a r * b r)⁻¹,δ)
def rotation (i : Fin 4) : Framed r := (1, turn r i)
def forget : Framed r →* Triangle r := MonoidHom.fst _ _

theorem lifted_product (δ : Frames r 4) :
    zero r * one r * infinity r δ = (1,δ) := by
  ext <;> simp [zero, one, infinity, -mul_inv_rev]

theorem peripheral_powers (δ : Frames r 4) :
    zero r ^ r = 1 ∧ one r ^ r = 1 ∧ infinity r δ ^ r = 1 := by
  constructor
  · apply Prod.ext <;> simp [zero, a_power]
  constructor
  · apply Prod.ext <;> simp [one, b_power]
  · apply Prod.ext <;> simp [infinity, inv_pow, ab_power, frame_power, -mul_inv_rev]

theorem central (i : Fin 4) : rotation r i ∈ Subgroup.center (Framed r) := by
  rw [Subgroup.mem_center_iff]
  rintro ⟨x,z⟩
  apply Prod.ext <;> simp [rotation, mul_comm z]

theorem rotation_power (i : Fin 4) : rotation r i ^ r = 1 := by
  apply Prod.ext <;> simp [rotation, frame_power]

theorem marks_kernel [NeZero r] :
    (forget r).ker = Subgroup.closure (Set.range (rotation r)) := by
  let ι := MonoidHom.inr (Triangle r) (Frames r 4)
  have e : (forget r).ker = ι.range := by
    ext x
    rcases x with ⟨a,z⟩
    constructor
    · intro h
      change a = 1 at h
      exact ⟨z, by subst a; rfl⟩
    · rintro ⟨y,h⟩
      change (1,y) = (a,z) at h
      exact (congrArg Prod.fst h).symm
  rw [e, MonoidHom.range_eq_map, ← turns_generate r 4, MonoidHom.map_closure,
    ← Set.range_comp]
  rfl

/-- Identification after forgetting all four marking frames. -/
def unframed : (Framed r ⧸ (forget r).ker) ≃* Triangle r :=
  QuotientGroup.quotientKerEquivOfSurjective _ (fun x => ⟨(x,1),rfl⟩)

theorem generate [NeZero r] :
    Subgroup.closure (insert (zero r) (insert (one r) (Set.range (rotation r)))) = ⊤ := by
  let H := Subgroup.closure (insert (zero r) (insert (one r) (Set.range (rotation r))))
  have hker : (forget r).ker ≤ H := by
    rw [marks_kernel]
    exact Subgroup.closure_mono (fun _ h => Or.inr (Or.inr h))
  have htri (x : Triangle r) : (x,1) ∈ H := by
    let F := H.comap (MonoidHom.inl (Triangle r) (Frames r 4))
    apply PresentedGroup.generated_by (relations r) F _ x
    intro j
    cases j
    · exact Subgroup.subset_closure (Set.mem_insert _ _)
    · exact Subgroup.subset_closure (Or.inr (Set.mem_insert _ _))
  rw [eq_top_iff]
  rintro ⟨x,z⟩ _
  have hz : ((1,z) : Framed r) ∈ H := hker (show (1,z) ∈ (forget r).ker from rfl)
  simpa only [Prod.mk_mul_mk, mul_one, one_mul] using H.mul_mem (htri x) hz

variable {G K E : Type*} [Group G] [Field K] [AddCommGroup E] [Module K E]

/-- The lifted peripheral relation gives a map from the explicit model into the target.
The marking homomorphism may have a kernel, allowing ineffective marking isotropy and
a product correction at infinity. -/
theorem lift_lantern (x y z : G) (u : Frames r 4 →* G)
    (centralImage : ∀ t, u t ∈ Subgroup.center G)
    (δ : Frames r 4) (lantern : x*y*z = u δ)
    (hx : x ^ r = 1) (hy : y ^ r = 1) (hz : z ^ r = 1) :
    ∃ f : Framed r →* G, f (zero r) = x ∧ f (one r) = y ∧ f (infinity r δ) = z ∧
      ∀ t, f (1,t) = u t := by
  have hxy : (x*y) ^ r = 1 := by
    have eq : x*y = u δ * z⁻¹ := by rw [← lantern,mul_inv_cancel_right]
    have c : Commute (u δ) z⁻¹ := (Subgroup.mem_center_iff.mp (centralImage δ) z⁻¹).symm
    rw [eq, c.mul_pow, ← map_pow, frame_power, map_one, inv_pow, hz, inv_one, one_mul]
  obtain ⟨φ,⟨ha,hb⟩,_⟩ := triangle_lift r x y hx hy hxy
  let f : Framed r →* G := {
    toFun := fun p => φ p.1 * u p.2
    map_one' := by simp
    map_mul' := by
      rintro ⟨g,t⟩ ⟨g',t'⟩
      simp only [Prod.mk_mul_mk, map_mul]
      have c : Commute (φ g') (u t) := Subgroup.mem_center_iff.mp (centralImage t) _
      exact c.mul_mul_mul_comm _ _ }
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · change φ (a r) * u 1 = x
    rw [ha,map_one,mul_one]
  · change φ (b r) * u 1 = y
    rw [hb,map_one,mul_one]
  · change φ (a r * b r)⁻¹ * u δ = z
    rw [map_inv,map_mul,ha,hb,← lantern,inv_mul_cancel_left]
  · intro t
    change φ 1 * u t = u t
    rw [map_one,one_mul]

/-- It is enough that the three peripheral loops and all markings
generate the target. The two-endpoint criterion then needs no input at
infinity apart from the r-th power and product relations. -/
theorem onto_of_lantern (x y z : G) (u : Frames r 4 →* G)
    (centralImage : ∀ t, u t ∈ Subgroup.center G)
    (δ : Frames r 4) (lantern : x*y*z = u δ)
    (hx : x ^ r = 1) (hy : y ^ r = 1) (hz : z ^ r = 1)
    (gen : Subgroup.closure (insert x (insert y (insert z (Set.range u)))) = ⊤) :
    ∃ f : Framed r →* G, Function.Surjective f ∧ f (zero r) = x ∧ f (one r) = y ∧
      ∀ t, f (1,t) = u t := by
  obtain ⟨f,ha,hb,hc,hu⟩ := lift_lantern r x y z u centralImage δ lantern hx hy hz
  refine ⟨f, MonoidHom.range_eq_top.mp ?_, ha,hb,hu⟩
  rw [eq_top_iff, ← gen, Subgroup.closure_le]
  rintro g (rfl|rfl|rfl|⟨t,rfl⟩)
  · exact ⟨zero r,ha⟩
  · exact ⟨one r,hb⟩
  · exact ⟨infinity r δ,hc⟩
  · exact ⟨(1,t),hu t⟩

/-- In characteristic zero no extra affine-translation hypothesis is
needed for a marking rotation: it has finite order. -/
theorem marking_affine [CharZero K] [NeZero r] (p : Period K (Framed r) E)
    (linear : ∀ i, p.T (rotation r i) = 1) :
    ∀ g ∈ Set.range (rotation r), ∀ z, p.act g z = z := by
  rintro _ ⟨i,rfl⟩
  apply (p.mem_kernel _).mpr
  refine ⟨linear i, ?_⟩
  have h := p.multiple _ (linear i) r
  rw [rotation_power, p.b_one, ← Nat.cast_smul_eq_nsmul K] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne r))

/-- Every period with trivial frame action descends to the concrete
triangle group. This is independent of the particular three chosen lifts. -/
theorem unframe_period [CharZero K] [NeZero r] (p : Period K (Framed r) E)
    (linear : ∀ i, p.T (rotation r i) = 1) :
    ∀ g, (p.pull (MonoidHom.inl (Triangle r) (Frames r 4))).act (forget r g) = p.act g := by
  have hk : (forget r).ker ≤ p.kernel := by
    rw [marks_kernel, Subgroup.closure_le]
    exact marking_affine r p linear
  rintro ⟨g,t⟩
  have hm : ((1,t) : Framed r) ∈ p.kernel :=
    hk (show (1,t) ∈ (forget r).ker from rfl)
  funext z
  change p.act (g,1) z = p.act (g,t) z
  rw [show ((g,t) : Framed r) = (g,1) * (1,t) by simp, p.act_mul, hm z]

/-- A presentation cover suffices: no independent generator or affine
marking assumption is needed, even on the target. -/
theorem principal_on_cover [CharZero K] [NeZero r] (p : Period K G E)
    (f : Framed r →* G) (onto : Function.Surjective f)
    (mark : ∀ i, p.T (f (rotation r i)) = 1)
    (ξ P₀ P₁ : E) (b₀ : p.b (f (zero r)) = 0)
    (b₁ : p.b (f (one r)) = ξ - p.T (f (one r)) ξ)
    (decomp : ξ = P₁ - P₀)
    (h₀ : p.T (f (zero r)) P₀ = P₀) (h₁ : p.T (f (one r)) P₁ = P₁) :
    p.Principal := by
  apply p.principal_of_surjective f onto
  apply (p.pull f).principal_iff.mpr
  exact ⟨-P₀,(p.pull f).four_point_fixed (generate r)
    (marking_affine r (p.pull f) mark) b₀ b₁ decomp h₀ h₁⟩

/-- For a quotient of the explicit presentation with trivial linear marking action, the
generators and affine marking identities give the `gen` and `mark` fields used by
`interval_slice` in `LeanK6/Rigidity/PeriodMaps/IntervalSlice.lean`. -/
theorem slice_inputs [CharZero K] [NeZero r] (p : Period K G E)
    (f : Framed r →* G) (onto : Function.Surjective f)
    (mark : ∀ i, p.T (f (rotation r i)) = 1) :
    Subgroup.closure (insert (f (zero r)) (insert (f (one r))
      (Set.range (f ∘ rotation r)))) = ⊤ ∧
    (∀ g ∈ Set.range (f ∘ rotation r), ∀ z, p.act g z = z) := by
  constructor
  · rw [Set.range_comp, ← Set.image_insert_eq, ← Set.image_insert_eq,
      ← MonoidHom.map_closure, generate, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr onto
  · rintro g ⟨i,rfl⟩
    exact marking_affine r (p.pull f) mark _ (Set.mem_range_self i)

/-- The three-marking model has only rotations, a finite group. -/
theorem trivalent [CharZero K] [NeZero r] (p : Period K (Frames r 3) E) :
    p.Principal := p.finite_group

end LeanK6.PeriodMaps.Four
