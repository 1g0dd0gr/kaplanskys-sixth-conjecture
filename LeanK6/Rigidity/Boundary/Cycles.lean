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

public import LeanK6.Rigidity.Boundary.Coboundary
public import LeanK6.Rigidity.PeripheralLoops.Presentation
public import LeanK6.Rigidity.PeriodForms.Disk
public import LeanK6.Rigidity.Boundary.Homeo
public import LeanK6.ColoredSpheres.InvariantHomology.HomologyBound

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

section Vanishing
variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  {h : Theory} {M : TwistedSpheres h r} (sem : Semisimple (u.T.comp D.disk))
  [Fintype ι] (K : RealChambers M) (μ : Integral ℂ J)
  [Module.Finite ℂ J]
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (hC : ∀ i, (C i).act T.curl = 1)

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

variable {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[ℂ] LeanK6.GroundField.SplitAlg ℂ d)

include hs hC e in
/-- The two brackets in (4.4) are fixed by the corresponding inertia.
The common fixed point is minus the second bracket. We work on the
image of the uncut invariant space, then transport back. -/
theorem slice_principal {H X : Type} [Group H] [AddCommGroup X] [Module ℂ X]
    (q : Period ℂ H (Dual ℂ X)) (s : IntervalSlice τ T D₄ r q)
    (φ : Dual ℂ (Payload ℂ B 2)) (hφ : φ.comp (b₃ ℂ B) = ξ) :
    q.Principal := by
  obtain ⟨o, d, h₀, h₁, marks⟩ := interval_quotient τ T D₄ r q s
  let i := (LinearMap.range s.a).subtype
  let P₀ := φ.comp ((face ℂ B 2 1).comp i) + φ.comp ((lastFace ℂ B 2).comp i)
  let P₁ := φ.comp ((face ℂ B 2 0).comp i) + φ.comp ((face ℂ B 2 2).comp i)
  have split : (ξ).comp i = P₁ - P₀ := by
    rw [← hφ,difference]
    apply LinearMap.ext
    intro x
    simp only [P₀,P₁,terminal,Unpack.initial,LinearMap.comp_apply,LinearMap.sub_apply,
      LinearMap.add_apply,map_sub,map_add]
    rfl
  have ht := disk_curl C T hs hC
  have pr : d.period.Principal := by
    refine Four.principal_on_cover r d.period s.f s.onto marks _ P₀ P₁ h₀ h₁ split ?_ ?_
    · exact (map_add _ _ _).trans (congrArg₂ (· + ·)
        (quotient_face_pin τ T D₄ r q s d false _ (fun x hx =>
          (initial_faces τ T μ e hs (disk_compat C T) ht x hx).1) φ)
        (quotient_face_pin τ T D₄ r q s d false _ (fun x hx =>
          (initial_faces τ T μ e hs (disk_compat C T) ht x hx).2) φ))
    · exact (map_add _ _ _).trans (congrArg₂ (· + ·)
        (quotient_face_pin τ T D₄ r q s d true _ (fun x _ =>
          first_slot τ T hs (disk_compat C T) ht x) φ)
        (quotient_face_pin τ T D₄ r q s d true _ (fun x hx =>
          complement_slot τ e T hs (disk_compat C T) ht x hx) φ))
  obtain ⟨z,hz⟩ := pr
  refine ⟨uncutMap s.a z + o,?_⟩
  intro g
  have tr := d.reading g
  rw [hz,map_sub,d.linear] at tr
  change uncutMap s.a z - q.T g (uncutMap s.a z) = q.b g - (o - q.T g o) at tr
  rw [map_add,← sub_add_cancel (q.b g) (o - q.T g o),← tr]
  abel

variable (R : Type) [CommRing R] [Algebra ℂ R] [Algebra R (DiskAlg C T)]
  [IsScalarTower ℂ R (DiskAlg C T)]
  (hR : ∀ a : R, algebraMap R (DiskAlg C T) a ∈ invSpace (diskAct C T))

include sem K μ hs hC e hR in
theorem anchor_vanishes_of_period
    (high : ∀ z : Chains ℂ (DiskAlg C T) 3, concentrated C T (tally p) z →
      tens ℂ (DiskAlg C T) (differential ℂ (DiskAlg C T) 3) z = 0 → Covered ℂ (DiskAlg C T) R z)
    (i : (pieces C T 3).index) (hi : hits C T 3 (tally p) i)
    (ds : Selection.DegreeSlice C T α u D₀ r) (closed : (ξ).comp (b₄ ℂ B) = 0) :
    cls (restriction D (anchorOf 3 hi) hi).period = 0 := by
  have ht := disk_curl C T hs hC
  have := fiber_finite (C := C) (T := T) (p := p) 3 hi
  have A := rowAt_spec D M 3 (by omega) (fourGroup r) K.chamber (K.chamber 0) sem hi
  obtain ⟨ends⟩ := exists_endpoint D K sem hi
  let f := (restriction D (anchorOf 3 hi) hi).f
  obtain ⟨e₁,e₂,e₃,e₄⟩ := i
  let v : RawVertex C T (tally p) (centralRows D K sem).rows.primitive (u.pull f)
      ((centralPaths D K sem).motion hs hC) := {
    e := e₁
    a := e₂
    b := e₃
    c := e₄
    ordered := hi
    iden := uncutOf u ((centralRows D K sem).b (e₁,e₂,e₃,e₄))
      (anchorOf (C := C) (T := T) (p := p) 3 hi).fiber A.fiber f (Peripheral.presentation r).toMonoidHom
      (Peripheral.presentation r).surjective 1 (fun x => by
        rw [Peripheral.presentation_eq,central_loop D K sem _ hi,one_mul,inv_one,mul_one]
        rfl)
    endpoint := ends }
  obtain ⟨s,hs'⟩ := RawVertex.slice C T (tally p) μ (centralRows D K sem).rows.primitive (u.pull f)
    ((centralPaths D K sem).motion hs hC) ht v
  obtain ⟨φ,_,_,hφ⟩ := coboundary_of_period D sem K μ hs R hR high ds closed
  obtain ⟨z,hz⟩ := slice_principal D sem K μ hs hC e (u.pull f)
    (Selection.normalized_slice C T α μ D₀ s hs') φ hφ
  let a := restriction D (anchorOf 3 hi) hi
  have zero : cls a.period = 0 := (class_zero _).mpr ⟨a.fiber z,fun g => by
    change a.fiber (u.b (a.f g)) = a.fiber z - a.T g (a.fiber z)
    rw [← a.flat,← map_sub]
    exact congrArg a.fiber (hz g)⟩
  exact zero

include sem K μ hs hC e hR in
theorem anchor_vanishes
    (high : ∀ z : Chains ℂ (DiskAlg C T) 3, concentrated C T (tally p) z →
      tens ℂ (DiskAlg C T) (differential ℂ (DiskAlg C T) 3) z = 0 → Covered ℂ (DiskAlg C T) R z)
    (i : (pieces C T 3).index) (hi : hits C T 3 (tally p) i) (L : ChamberLift K) :
    cls (restriction D (anchorOf 3 hi) hi).period = 0 := by
  have : IsSemisimpleRing J := LeanK6.TraceBounds.semisimple_of_involutive hs
  exact anchor_vanishes_of_period D sem K μ hs hC e R hR high i hi
    (degree_comparisons D sem K μ hs hC L) (closed_period D sem K μ hs hC L)

include sem K μ hs hC e hR in
/-- Proposition 4.4 with (3.2) as the homological input. -/
theorem proposition_4_4
    (high : ∀ z : Chains ℂ (DiskAlg C T) 3, concentrated C T (tally p) z →
      tens ℂ (DiskAlg C T) (differential ℂ (DiskAlg C T) 3) z = 0 → Covered ℂ (DiskAlg C T) R z)
    (i : (pieces C T 3).index) (hi : hits C T 3 (tally p) i) (c : Arrival C T p 3 i)
    (x y : M.X 3) (L : ChamberLift K) : restrictedForm D M (by omega) c hi x y = 0 := by
  rw [restrictedForm_eq D M sem (by omega) c (anchorOf 3 hi) hi,restrictedForm,
    anchor_vanishes D sem K μ hs hC e R hR high i hi L,map_zero]
  rfl

include sem μ hs hC e hR in
theorem Tangent.proposition_4_4 {M : TwistedSpheres theory r} [IsSemisimpleRing J]
    (K : RealChambers M)
    (high : ∀ z : Chains ℂ (DiskAlg C T) 3, concentrated C T (tally p) z →
      tens ℂ (DiskAlg C T) (LeanK6.ColoredSpheres.Bar.differential ℂ (DiskAlg C T) 3) z = 0 → Covered ℂ (DiskAlg C T) R z)
    (i : (pieces C T 3).index) (hi : hits C T 3 (tally p) i) (c : Arrival C T p 3 i)
    (L : ChamberLift K) :
    letI := fiber_finite (C:=C) (T:=T) (p:=p) 3 hi
    let X := Tangent.sphereModel M (Nat.le_succ 2)
    ∀ (x : M.X 3) (v : X.K.E), Tangent.differential X (restrictedForm D M (by omega) c hi) x v = 0 :=
  Tangent.zero_of_anchor D M sem (Nat.le_succ 2) μ hs hC hi
    (anchor_vanishes D sem K μ hs hC e R hR high i hi L) c

end Vanishing
section Paper
open LeanK6.PeriodMaps.Sphere LeanK6.PeriodMaps.Sphere.Geo
open SphericalChart Latitude LeanK6.GroundField LeanK6.PeriodMaps.Spheres
variable {J : Type} [Ring J] [HopfAlgebra ℂ J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)] (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))

/-- Proposition 3.5 in the period calculation. In high multidegree every 3-cycle agrees
with a central insertion modulo a Hochschild boundary. -/
def CoveredCycles : Prop :=
  let B := DiskAlg (diagonal e) (T.doubled hs)
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℂ R) (_ : Algebra R B)
    (_ : IsScalarTower ℂ R B),
    (∀ x : R, algebraMap R B x ∈ invSpace (diskAct (diagonal e) (T.doubled hs))) ∧
      Sphere.HighChains e T hs R

/-- Proposition 4.4. The restriction of each cocycle to every four-point central piece is
cohomologically trivial. -/
def FourPointVanishing : Prop :=
    ∃ N : ℕ, ∀ p : List (Fin n), (∀ i, N ≤ tally p i) →
      ∀ (r : ℕ) [NeZero r] (hr : T.curl ^ r = 1)
        (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
        (z : Period ℂ _ (Module.Dual ℂ (invSpace (doubleWord e p).act)))
        (hz : z.T = Adjoint.dualAction (doubleSphereRoot e T hs p h y hr))
        (i : (pieces (diagonal e) (T.doubled hs) 3).index)
        (hi : hits (diagonal e) (T.doubled hs) 3 (tally p) i)
        (c : Arrival (diagonal e) (T.doubled hs) p 3 i),
        letI := fiber_finite (C:=diagonal e) (T:=T.doubled hs) (p:=p) 3 hi
        let X := Tangent.sphereModel (spheres (r:=r)) (Nat.le_succ 2)
        ∀ (x : (spheres (r:=r)).X 3) (v : X.K.E),
          Tangent.differential X
            (restrictedForm (diskPeriodLaw e T hs r hr p h y z hz)
              (spheres (r:=r)) (by omega) c hi) x v = 0

end Paper
end LeanK6.Divisibility.BoundaryRigidity
end
