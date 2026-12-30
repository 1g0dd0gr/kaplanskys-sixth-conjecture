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

public import LeanK6.Rigidity.PeriodCoordinates
public import LeanK6.Rigidity.Boundary.Chamber
public import LeanK6.Rigidity.DiskPeriods.Descent
public import LeanK6.Algebra.Double.Semisimple

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1850000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6200

namespace LeanK6.Divisibility.BoundaryRigidity
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon Atlas
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.TraceBounds.AntipodeTrace
open DiskBraids DiskBraids.Cable Harmonic Unpack
open LeanK6.Statements.Boundary
open scoped unitInterval TensorProduct

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  {h : Theory} {M : TwistedSpheres h r} (sem : Semisimple (u.T.comp D.disk))
  [Fintype ι] (K : RealChambers M) (μ : Integral ℂ J)


local notation "B" => DiskAlg C T
local notation "τ" => diskAct C T
local notation "α" => tally p
local notation "A₅" => multiAction C T 4
local notation "F₅" => chamber C T
local notation "q₄" => Selection.take (Selection.words C T 3) α
local notation "q₅" => Selection.take (Selection.words C T 4) α
local notation "f₊" => nonemptyPart C T
local notation "N₄" => normalize4 τ μ f₊
local notation "D₀" => interval₀ D sem K μ
local notation "D₄" => Selection.normalized C T α μ D₀
local notation "ξ" => Form.read D₄ standard

section Five

variable
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (hC : ∀ i, (C i).act T.curl = 1)

/-- Apply the descent of Lemma 4.2 with t = 5 throughout the chamber. All five edges have
the same normalizing point. -/
def chamberForm (L : ChamberLift K) (w : M.X 4 → M.X 4 → Dual ℂ (Payload ℂ B 4)) :=
  Family.ofPrimitive (fun t : Point => w (L.map t) (L.map x₀))

variable {w : M.X 4 → M.X 4 → Dual ℂ (Payload ℂ (DiskAlg C T) 4)}
  (hw : Descent D M (by omega) μ w)

include hw in
theorem five_value (s t : Point) {i : (pieces C T 4).index} (hi : hits C T 4 (tally p) i)
    (v : invSpace ((multiAction C T 4).src i)) :
    w (K.pentagon s) (K.pentagon x₀) (quotientMap C T 4 i v) -
    w (K.pentagon t) (K.pentagon x₀) (quotientMap C T 4 i v) =
      onRow C T 4 ((fiveRows D K sem).rows.primitive) i v s - onRow C T 4 ((fiveRows D K sem).rows.primitive) i v t := by
  let c := anchorOf (C := C) (T := T) (p := p) 4 hi
  erw [hw.pull i hi c, hw.pull i hi c]
  have e (z : Point) : ((fiveRows D K sem).rows.primitive).values z i - ((fiveRows D K sem).rows.primitive).values x₀ i =
      restrictedForm D M (by omega) c hi (K.pentagon z) (K.pentagon x₀) :=
    active_value D sem (by omega) (MulEquiv.refl _) K.pentagon (K.pentagon x₀) hi _
      (rowAt_spec D M 4 (by omega) (MulEquiv.refl _) K.pentagon (K.pentagon x₀) sem hi) z x₀
  rw [← e s, ← e t, LinearMap.sub_apply,LinearMap.sub_apply,sub_sub_sub_cancel_right]
  rfl

include hs hC hw in
/-- Clutching on an edge agrees with multiplying the two corresponding
entries. The last edge uses the rotated list via `RibbonOperators.glue`. -/
theorem edge_of_descent (L : ChamberLift K) (i : (chamber C T).index) (hi : hits C T 4 (tally p) i)
    (b : Fin 5) (x : invSpace ((multiAction C T 4).src i))
    (z : Payload ℂ (DiskAlg C T) 3)
    (hz : z = (bundles C T).q (RibbonOperators.merge C T i b) (RibbonOperators.glue C T i b x).val) :
    Form.Compare D₀ (chamberForm K L w) (Atlas.value ℂ z) (Atlas.value ℂ ((F₅).q i x.val))
      (parameter b) (road b).2.2 := by
  subst z
  let e := (centralComparisons D K sem).incidence hs hC
  intro t l l' _ _
  apply Filter.Eventually.of_forall
  intro s
  let j := RibbonOperators.merge C T i b
  let v := RibbonOperators.glue C T i b x
  let path := (road b).2.2
  change ((D₀).g l (parameter b s)).toAdd ((pieces C T 3).q j v.val) -
      ((D₀).g l (parameter b t)).toAdd ((pieces C T 3).q j v.val) =
    w (L.map (path s)) (L.map x₀) (quotientMap C T 4 i x) -
      w (L.map (path t)) (L.map x₀) (quotientMap C T 4 i x)
  unfold path
  rw [L.boundary b s,L.boundary b t,L.corner,five_value D sem K μ hw _ _ hi, descended_at, descended_at]
  exact e.clutch i hi b x s t

include hs hC in
theorem degree_of_edges (L : ChamberLift K)
    (w₅ : M.X 4 → M.X 4 → Dual ℂ (Payload ℂ (DiskAlg C T) 4))
    (side : ∀ (i : (chamber C T).index) (_hi : hits C T 4 (tally p) i)
      (b : Fin 5) (x : invSpace ((multiAction C T 4).src i))
      (z : Payload ℂ (DiskAlg C T) 3),
      z = (bundles C T).q (RibbonOperators.merge C T i b) (RibbonOperators.glue C T i b x).val →
      Form.Compare D₀ (chamberForm K L w₅) (Atlas.value ℂ z) (Atlas.value ℂ ((F₅).q i x.val))
        (parameter b) (road b).2.2) : Selection.DegreeSlice C T α u D₀ r := by
  refine Incidence.degree C T α μ u r D₀ (chamberForm K L w₅) ?_
  exact {
    turn := fun i hi x =>
      compare_rows C T 3 μ ((centralRows D K sem).rows.primitive) ((centralRows D K sem).rows.primitive) i x (cycle C T i) (turn C T i x) standard standard.symm
        _ rfl _ (turn_spin C T i x) (by
          intro s t
          let e := (centralRotation D K sem i hi).edge (RibbonOperators.cycleRows C T 2 i)
            (RibbonOperators.cycleRows_equiv C T 2 i) (rotation_cell C T 2 i)
          exact (e.compare ((centralRows D K sem).rows.onto _ (cycle_hits C T i hi)) x s t).symm)
    label := by
      intro a b c l hl v w x z
      obtain ⟨s⟩ := scalar_pullback (centralRows D K sem).rows (centralScalar D K sem) _ hl
        (units4 C T a b c l v w x z)
        (MotionAt.flat C T a b c l v w x z ((centralPaths D K sem).motion hs hC a b c l hl))
      rw [← units4_val C T a b c l v w x z]
      exact paired_germ C T μ u ((centralRows D K sem).rows.primitive) _ _ s
    edge := fun i hi x =>
      ⟨side i hi 0 x _ (glue_face C T i 0 x),
       side i hi 1 x _ (glue_face C T i 1 x),
       side i hi 2 x _ (glue_face C T i 2 x),
       side i hi 3 x _ (glue_face C T i 3 x),
       side i hi 4 x _ (glue_last C T hs (disk_curl C T hs hC) i x)⟩ }

include hs hC in
/-- Simultaneous comparisons on the selected multidegree. The five-point
form used by `rim_sides` comes from the unique harmonic descent. -/
theorem degree_comparisons [IsSemisimpleRing J] (L : ChamberLift K) : Selection.DegreeSlice C T α u D₀ r := by
  obtain ⟨w₅,hw₅,-,-⟩ := Disks.lemma_4_2 D M sem (m := 4) (by omega) μ hs hC
  exact degree_of_edges D sem K μ hs hC L w₅ (edge_of_descent D sem K μ hs hC hw₅ L)

end Five

/-- The reading already factors through the Haar projection. -/
theorem haar_reading : (ξ).comp (tensorAct τ 3 μ.e) = ξ := by
  apply LinearMap.ext
  intro x
  have e : Form.Compare D₄ D₄ (probe (tensorAct τ 3 μ.e x)) (probe x) standard standard :=
    by
      apply project_equal (Unpack.project (L:=ℂ) D₀ q₄) N₄
      exact (normalize4_haar τ μ f₊ (nonemptyPart_equiv C T) x)
  exact e.eq _ _ _ _ _ _

/-- A zero-degree entry is a scalar times the empty disk. -/
theorem unit_reading : UnitSlots ξ := by
  have hu (e a b c : DiskAlg C T) (he : e=1 ∨ a=1 ∨ b=1 ∨ c=1) :
      Form.ZeroAlong D₄ (probe (word4 (k:=ℂ) e a b c)) standard :=
    by
      apply project_kill (Unpack.project (L:=ℂ) D₀ q₄) N₄
      exact (normalize4_unit τ μ f₊ (nonemptyPart_one C T) e a b c he)
  intro a b c
  exact ⟨(hu 1 a b c (Or.inl rfl)).zero _ _ _,
    (hu a 1 b c (Or.inr (Or.inl rfl))).zero _ _ _,
    (hu a b 1 c (Or.inr (Or.inr (Or.inl rfl)))).zero _ _ _,
    (hu a b c 1 (Or.inr (Or.inr (Or.inr rfl)))).zero _ _ _⟩

variable [Module.Finite ℂ J]
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (hC : ∀ i, (C i).act T.curl = 1)

include hs hC in
/-- Reversing the lifted interval gives the negative of the original integral.
On invariant tensors the cyclic permutation is given by an ordinary rotation. -/
theorem cyclic (d : Selection.DegreeSlice C T α u D₀ r) :
    ∀ a b c t : DiskAlg C T, Unpack.interval ξ a b c t = -Unpack.interval ξ t a b c := by
  apply reverse_all τ ξ μ hs (haar_reading D sem K μ)
  intro x _
  have e : Form.Compare D₄ D₄ (probe x) (probe (peel ℂ B 2 x)) standard standard.symm := by
    apply project_symm (Unpack.project D₀ q₄) N₄
    obtain ⟨hx,hf'⟩ := normalize4_mem τ μ f₊ (nonemptyPart_equiv C T) (nonemptyPart_idem C T) x
    rw [normalize4_cyclic τ μ f₊ hs x]
    apply project_symm D₀ q₄
    let s := Selection.projectors C T α μ
    obtain ⟨h₁,h₂⟩ := s.fixed _ hx hf'
    rw [s.cyclic,← spin_fixed τ T hs (disk_curl C T hs hC) _ _ h₂]
    exact d.rotate _ h₁
  have k := e.eq _ _ _ _ _ _
  rw [Form.read_reverse] at k
  exact k

include hs in
theorem pentagon (j : Selection.DegreeSlice C T α u D₀ r)
    (e a b c d : DiskAlg C T)
    (he : e ∈ positives C T) (ha : a ∈ positives C T) (hb : b ∈ positives C T)
    (hc : c ∈ positives C T) (hd : d ∈ positives C T) :
    Sides D₄ (tensorAct τ 4 μ.e (e ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] d))))) := by
  let s := Selection.projectors C T α μ
  apply normalize4_sides τ μ f₊ (nonemptyPart_equiv C T) (Unpack.project D₀ q₄)
    (positives C T) (fun _ h => nonemptyPart_positive C T h)
    (fun _ h _ h' => positives_mul C T h h') hs (disk_compat C T) he ha hb hc hd
  exact s.sides _ _ _ _ _ _ _ _ _ _ _ (j.pentagon _ (s.five e a b c d he ha hb hc hd))

include sem hs hC in
/-- Lemma 4.3. The coboundary is a sum of five differences between the
values of the same primitive at corners. Degree-zero slots are handled
by the unit cancellations using the reversal identity. -/
theorem lemma_4_3_of_degree {w : M.X 3 → M.X 3 → Dual ℂ (Payload ℂ (DiskAlg C T) 3)}
    (hw : Descent D M (by omega) μ w) (L : ChamberLift K)
    (ds : Selection.DegreeSlice C T α u D₀ r) :
    let ξ' : Dual ℂ (Payload ℂ (DiskAlg C T) 3) := w (L.seg 1) (L.seg 0)
    (∀ a b c d : DiskAlg C T, ξ' (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] d))) =
      -ξ' (d ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c)))) ∧
    ξ'.comp (b₄ ℂ (DiskAlg C T)) = 0 ∧
    ∀ a b c d e : DiskAlg C T,
      ξ' ((e*a) ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] d))) - ξ' (e ⊗ₜ[ℂ] ((a*b) ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] d))) +
        ξ' (e ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] ((b*c) ⊗ₜ[ℂ] d))) - ξ' (e ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] (c*d)))) +
        ξ' ((d*e) ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c))) = 0 := by
  intro ξ'
  have eq : ξ = ξ' := by
    unfold ξ'
    rw [L.seg_eq]
    exact period_reading D sem K μ hw (haar_reading D sem K μ)
  have cyc := cyclic D sem K μ hs hC ds
  have closed : (ξ).comp (b₄ ℂ B) = 0 := by
    classical
    rw [← LinearMap.ker_eq_top,eq_top_iff,← quints_full ℂ _ (positives_full C T),Submodule.span_le]
    rintro _ ⟨⟨e,a,b,c,d⟩,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,LinearMap.comp_apply]
    change ξ (b₄ ℂ B (e.val ⊗ₜ[ℂ] (a.val ⊗ₜ[ℂ] (b.val ⊗ₜ[ℂ] (c.val ⊗ₜ[ℂ] d.val))))) = 0
    by_cases unit : e.val = 1 ∨ a.val = 1 ∨ b.val = 1 ∨ c.val = 1 ∨ d.val = 1
    · rw [interval_eval]
      exact unit_slots _ (unit_reading D sem K μ) cyc _ _ _ _ _ unit
    · push Not at unit
      obtain ⟨he,ha,hb,hc,hd⟩ := unit
      exact averaged_corners τ ξ μ hs (disk_compat C T) (haar_reading D sem K μ) _
        ((pentagon D sem K μ hs ds _ _ _ _ _ (e.property.resolve_left he)
          (a.property.resolve_left ha) (b.property.resolve_left hb) (c.property.resolve_left hc)
          (d.property.resolve_left hd)).corners _ _)
  rw [← eq]
  exact ⟨cyc,closed,fun a b c d e => (interval_eval ξ e a b c d).symm.trans
    (LinearMap.congr_fun closed _)⟩

include sem hs hC in
theorem lemma_4_3 {w : M.X 3 → M.X 3 → Dual ℂ (Payload ℂ (DiskAlg C T) 3)}
    (hw : Descent D M (by omega) μ w) (L : ChamberLift K) :
    let ξ' : Dual ℂ (Payload ℂ (DiskAlg C T) 3) := w (L.seg 1) (L.seg 0)
    (∀ a b c d : DiskAlg C T, ξ' (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] d))) =
      -ξ' (d ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c)))) ∧
    ξ'.comp (b₄ ℂ (DiskAlg C T)) = 0 ∧
    ∀ a b c d e : DiskAlg C T,
      ξ' ((e*a) ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] d))) - ξ' (e ⊗ₜ[ℂ] ((a*b) ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] d))) +
        ξ' (e ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] ((b*c) ⊗ₜ[ℂ] d))) - ξ' (e ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] (c*d)))) +
        ξ' ((d*e) ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c))) = 0 := by
  have : IsSemisimpleRing J := LeanK6.TraceBounds.semisimple_of_involutive hs
  exact lemma_4_3_of_degree D sem K μ hs hC hw L (degree_comparisons D sem K μ hs hC L)

end LeanK6.Divisibility.BoundaryRigidity
end
