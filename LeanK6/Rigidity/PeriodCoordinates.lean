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

public import LeanK6.Rigidity.BoundaryRestriction
public import LeanK6.ColoredSpheres.TensorActions.Blocks

@[expose] public section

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

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  {h : Theory} (M : TwistedSpheres h r) (sem : Semisimple (u.T.comp D.disk))

section Period
variable [Fintype ι] {M} (K : RealChambers M) (μ : Integral ℂ J)

local notation "B" => DiskAlg C T

/-- The primitive along the interval, on the quotient blocks. -/
abbrev interval₀ := descended C T 3 μ (centralRows D K sem).rows.primitive

include sem in
/-- The primitives of a restriction along any family of points of the cover. -/
theorem active_value {m : ℕ} (hm : 2 ≤ m) {H X : Type} [Group H] (φ : H ≃* Twisted m r)
    (γ : X → M.X m) (x₀ : M.X m) {i : (pieces C T m).index} (hi : hits C T m (tally p) i)
    (R : Row (C := C) (T := T) (p := p) m u H X i) (A : Row.Active D M m hm φ γ x₀ hi R)
    (t s : X) :
    R.L (cls R.b.period) t - R.L (cls R.b.period) s =
      restrictedForm D M hm (anchorOf m hi) hi (γ t) (γ s) := by
  have := fiber_finite (C := C) (T := T) (p := p) m hi
  obtain ⟨q,L⟩ := R
  obtain ⟨loop,fib,form,semi⟩ := A
  dsimp only at loop fib form semi ⊢
  subst form
  rw [h.lift_sub (M.str m hm) φ.symm.toMonoidHom γ x₀ _ semi]
  let q' := restriction D (anchorOf m hi) hi
  have act (g : Twisted m r) : q.f (φ.symm g) = q'.f g := by
    rw [loop,MulEquiv.apply_symm_apply]
    rfl
  have fib' : q.fiber = q'.fiber := fib
  have lin (g : Twisted m r) (z) : q'.T g z = q.T (φ.symm g) z := by
    obtain ⟨z,rfl⟩ := surj_fiber D (anchorOf m hi) hi z
    rw [← q'.flat,← act g,← fib',q.flat]
  exact form_prism h (M.str m hm) q'.period
    (q.period.pull φ.symm.toMonoidHom) LinearMap.id lin 0 (fun g => by
      rw [map_zero,sub_zero,add_zero]
      change q.fiber (u.b (q.f (φ.symm g))) = q'.fiber (u.b (q'.f g))
      rw [fib',act])
    (restriction_semisimple D M sem hm _ hi) semi _ _

/-- The value of the central row is the restricted form between two points of the chamber. -/
theorem central_value (t s : I) {i : (pieces C T 3).index} (hi : hits C T 3 (tally p) i) :
    (centralRows D K sem).rows.primitive.values t i -
      (centralRows D K sem).rows.primitive.values s i =
    restrictedForm D M (by omega) (anchorOf 3 hi) hi (K.chamber t) (K.chamber s) :=
  active_value D sem (by omega) (fourGroup r) K.chamber (K.chamber 0) hi _
    (rowAt_spec D M 3 (by omega) (fourGroup r) K.chamber (K.chamber 0) sem hi) t s

theorem kill {V : Type} [AddCommGroup V] [Module ℂ V] (P : Dual ℂ V) (Q : Module.End ℂ V) {v : V}
    (h : v = 0) : P (Q v) = 0 := by
  rw [h,map_zero,map_zero]

/-- The period ξ of §4.3 is the reading of the chamber used by the proof of Theorem 4.5. -/
theorem period_reading [Module.Finite ℂ J]
    {w : M.X 3 → M.X 3 → Dual ℂ (pieces C T 3).total}
    (hw : Descent D M (by omega) μ w)
    (haar : (Form.read (Selection.normalized C T (tally p) μ (interval₀ D sem K μ)) standard).comp
      (tensorAct (diskAct C T) 3 μ.e) = Form.read (Selection.normalized C T (tally p) μ (interval₀ D sem K μ)) standard) :
    Form.read (Selection.normalized C T (tally p) μ (interval₀ D sem K μ)) standard =
      w (K.chamber 1) (K.chamber 0) := by
  let ξ : Dual ℂ (Payload ℂ (DiskAlg C T) 3) :=
    Form.read (Selection.normalized C T (tally p) μ (interval₀ D sem K μ)) standard
  have split (z : Payload ℂ (DiskAlg C T) 3) : ξ z = Form.read (interval₀ D sem K μ) standard
      (Selection.take (Selection.words C T 3) (tally p)
        (normalize4 (diskAct C T) μ (nonemptyPart C T) z)) := by
    have e₁ := Form.post_read (Form.post (interval₀ D sem K μ) (projectAdd (L := ℂ)
      (Selection.take (Selection.words C T 3) (tally p)))) (p := standard)
      (projectAdd (L := ℂ) (normalize4 (diskAct C T) μ (nonemptyPart C T)))
    have e₂ := Form.post_read (interval₀ D sem K μ) (p := standard) (projectAdd (L := ℂ)
      (Selection.take (Selection.words C T 3) (tally p)))
    rw [← e₂] at e₁
    exact LinearMap.congr_fun e₁.symm z
  have zero (v : Payload ℂ (DiskAlg C T) 3) (hv : cut4 (nonemptyPart C T) v = 0) : ξ v = 0 := by
    have k : normalize4 (diskAct C T) μ (nonemptyPart C T) v = 0 := by
      change tensorAct (diskAct C T) 3 μ.e (cut4 (nonemptyPart C T) v) = 0
      rw [hv]
      exact LinearMap.map_zero _
    exact (split v).trans (kill _ _ k)
  have fixed (v : Payload ℂ (DiskAlg C T) 3) (hv : Selection.onFour C T (tally p) v) :
      ξ v = Form.read (interval₀ D sem K μ) standard v := by
    rw [split,normalize4_fixed (diskAct C T) μ (nonemptyPart C T) hv.1 hv.2.1,
      Selection.take_eq (Selection.words C T 3) (tally p) _ hv.2.2]
  refine hw.eq_of sem (K.chamber 1) (K.chamber 0) ξ haar (fun i hi z => ?_) (fun i hi z => ?_)
  · by_cases ha : alive C T 3 i
    · have ne : tally (rows C T 3 i) ≠ tally p := fun e => hi ⟨ha,e⟩
      obtain ⟨l,hl⟩ := Function.ne_iff.mp ne
      let t : ι → ℂ := fun j => if j = l then 2 else 1
      have wt (a : ι → ℕ) : RibbonOperators.weight t a = 2 ^ a l := by
        change ∏ j, t j ^ a j = _
        rw [Finset.prod_eq_single l]
        · change (if l = l then (2:ℂ) else 1) ^ a l = _
          rw [ite_eq_left rfl]
        · intro j _ hj
          change (if j = l then (2:ℂ) else 1) ^ a j = _
          rw [ite_eq_right hj,one_pow]
        · exact fun hh => (hh (Finset.mem_univ l)).elim
      have h₁ := (Selection.normalized_homogeneous C T (tally p) μ (interval₀ D sem K μ) t
        (quotientMap C T 3 i z)).eq _ _ _ _ _ _
      have h₂ := color_on C T 3 i z.val t
      change ξ (Selection.words C T 3 t (quotientMap C T 3 i z)) =
        ξ (RibbonOperators.weight t (tally p) • quotientMap C T 3 i z) at h₁
      change Selection.words C T 3 t (quotientMap C T 3 i z) =
        RibbonOperators.weight t (tally (rows C T 3 i)) • quotientMap C T 3 i z at h₂
      rw [h₂,map_smul,map_smul,wt,wt,smul_eq_mul,smul_eq_mul] at h₁
      by_contra hne
      have hp := mul_right_cancel₀ hne h₁
      exact hl (Nat.pow_right_injective (le_refl 2) (by exact_mod_cast hp))
    · exact zero _ ((cut_on C T 3 i z.val).trans (ite_eq_right ha))
  · refine (fixed _ (row_onFour C T (tally p) i hi z)).trans ?_
    refine (descended_read C T 3 μ (centralRows D K sem).rows.primitive standard i z).trans ?_
    exact LinearMap.congr_fun (central_value D sem K 1 0 hi) z

variable [Module.Finite ℂ J]
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (hC : ∀ i, (C i).act T.curl = 1)

include hs hC in
theorem germs :
    Germs (diskAct C T) (Selection.normalized C T (tally p) μ (interval₀ D sem K μ)) μ
      (positives C T) :=
  Selection.normalized_germs C T (tally p) μ (interval₀ D sem K μ) u hs (disk_curl C T hs hC)
    (Incidence.degree C T (tally p) μ u r (interval₀ D sem K μ)
      (descended C T 4 μ (fiveRows D K sem).rows.primitive)
      (RawIncidence.incidence C T (tally p) μ u (centralRows D K sem).rows.primitive
        (fiveRows D K sem).rows.primitive hs (disk_curl C T hs hC)
        ((centralComparisons D K sem).incidence hs hC)))

/-- The chamber of the proof of Theorem 4.5. -/
def theChamber (R : Type) [CommRing R] [Algebra ℂ R] [Algebra R (DiskAlg C T)]
    [IsScalarTower ℂ R (DiskAlg C T)]
    (hR : ∀ a : R, algebraMap R (DiskAlg C T) a ∈ invSpace (diskAct C T)) :=
  intervalChamber (diskAct C T) μ hs (disk_compat C T) R hR (positives C T)
    (Selection.normalized C T (tally p) μ (interval₀ D sem K μ)) (germs D sem K μ hs hC)

omit [Fintype ι] [Module.Finite ℂ J] in
theorem scalar_invariant (x : ℂ) : algebraMap ℂ (DiskAlg C T) x ∈ invSpace (diskAct C T) := by
  intro g
  rw [Algebra.algebraMap_eq_smul_one,map_smul,diskAct_one,smul_comm]

end Period

section Paper
open LeanK6.PeriodMaps.Sphere LeanK6.PeriodMaps.Sphere.Geo
open SphericalChart Latitude LeanK6.GroundField LeanK6.PeriodMaps.Spheres
variable {J : Type} [Ring J] [HopfAlgebra ℂ J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)] (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))

/-- The hypotheses of the statements above hold for the groups Γ_α[r] and the dual blocks
W_α^* of the paper: each cocycle z with coefficients in W_α^* has the braid action
`braidPeriodLaw` and the motions `diskPeriodLaw`, and the local system is semisimple. -/
theorem paper_semisimple (r : ℕ) [NeZero r] (hr : T.curl ^ r = 1)
    (p : List (Fin n)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    (z : Period ℂ _ (Module.Dual ℂ (invSpace (doubleWord e p).act)))
    (hz : z.T = Adjoint.dualAction (doubleSphereRoot e T hs p h y hr)) :
    Semisimple (z.T.comp (diskPeriodLaw e T hs r hr p h y z hz).disk) := by
  have : Module.Finite ℂ J := Module.Finite.of_basis (splitBasis e)
  have ordered : (diskPeriodLaw e T hs r hr p h y z hz).disk.range = orderedRoot p h y r :=
    disk_ordered p h y r
  refine Family.semisimple_range z.T (orderedRoot p h y r).subtype
    (diskPeriodLaw e T hs r hr p h y z hz).disk ?_ ?_ ?_
  · rintro ⟨x,hx⟩
    rw [← ordered] at hx
    exact hx
  · intro x
    exact ⟨⟨(diskPeriodLaw e T hs r hr p h y z hz).disk x,ordered ▸ ⟨x,rfl⟩⟩,rfl⟩
  · rw [hz]
    exact semisimple_blocks e T hs r hr p h y

end Paper
end LeanK6.Statements.Boundary
