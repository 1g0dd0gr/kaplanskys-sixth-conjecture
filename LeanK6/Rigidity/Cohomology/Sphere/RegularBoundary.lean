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

public import LeanK6.Rigidity.Cohomology.Sphere.InvariantEval
public import LeanK6.Rigidity.Cohomology.Sphere.Quotient
public import LeanK6.Rigidity.StableArcs.ArcDisk
public import LeanK6.Rigidity.StableArcs.MarkDisk
public import LeanK6.Rigidity.CutMonodromy.CutSeen

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts LocalSystems.Arithmetic.Curve PointCollisions
open Geo.Latitude Geo.Latitude.Ramification Atlas.Punctures Filter
open scoped Topology
open LeanK6.Divisibility.MonodromyArithmetic
variable {α : Type*} (p : List α)
variable (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
variable {Z Q : Type*} [TopologicalSpace Z] [TopologicalSpace Q] {I : Type*} [Finite I]
variable (J : Z → Q) (π : C({u : I → ℂ // u ≠ 0},Q))
variable (j : C(SphereSpace p h,Z))

theorem AffineProjectiveCoordinates.seen
    (D : AffineProjectiveCoordinates p h y J π j) (hj : Topology.IsClosedEmbedding J)
    (hπ : ∀ (u : I → ℂ) (hu : u ≠ 0) (a : ℂ) (ha : a ≠ 0),
      π ⟨a • u, smul_ne_zero ha hu⟩ = π ⟨u, hu⟩) :
    LocalSystems.Edge.Seen j (sphereBase p h y)
      (Group.conjugatesOfSet (framedSpherePush p h y '' tested p)) := by
  refine LabeledCut.seen_partitions p h y j ?_ ?_
  · intro s
    let B := LabeledCut.present p (LabeledCut.standard s)
    have hx := B.stable (LabeledCut.standard_stable s)
    have F := NodeFamily.one_node p B.x hx.1 hx.2
    rw [LabeledCut.smoothing,B.arc_eq]
    obtain ⟨L⟩ := StableArc.labels F
    let Y := L.realized F
    exact D.arc_limit p h y J π j hj hπ (curve p B.x 1) (L.readings F Y 1)
      (L.meromorphic F Y 1) (L.readings_eq F Y 1)
  · intro i
    exact D.arc_limit p h y J π j hj hπ (markingOrdered p i 1)
      (StableArc.Rotation.readings p h i 1) (StableArc.Rotation.meromorphic p h i 1)
      (StableArc.Rotation.readings_eq p h i 1)

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Algebraic
open LeanK6.SphereDescent
open LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts
open scoped TensorProduct Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4800
open MvPolynomial

/-- Scalar functions presented by polynomials with a nowhere-zero denominator
on the specified coordinate image. -/
def RationalOn {X I : Type*} (q : X → I → ℂ) (f : X → ℂ) : Prop :=
  ∃ a b : MvPolynomial I ℂ, (∀x, MvPolynomial.eval (q x) b ≠ 0) ∧
    ∀ x, f x = MvPolynomial.eval (q x) a / MvPolynomial.eval (q x) b

namespace RationalOn
variable {X I : Type*} {q : X → I → ℂ} {f g : X → ℂ}

theorem polynomial (q : X → I → ℂ) (a : MvPolynomial I ℂ) :
    RationalOn q (fun x => MvPolynomial.eval (q x) a) :=
  ⟨a,1,fun _ => by simp,fun _ => by simp⟩

theorem constant (q : X → I → ℂ) (c : ℂ) : RationalOn q (fun _ => c) := by
  simpa only [MvPolynomial.eval_C] using! polynomial q (C c)

theorem coordinate (q : X → I → ℂ) (i : I) : RationalOn q (fun x => q x i) := by
  simpa only [MvPolynomial.eval_X] using! polynomial q (MvPolynomial.X i)

theorem congr (a : RationalOn q f) (h : ∀ x, f x = g x) : RationalOn q g := by
  obtain ⟨p,s,hs,d⟩ := a
  exact ⟨p,s,hs,fun x => (h x).symm.trans (d x)⟩

theorem add (a : RationalOn q f) (b : RationalOn q g) :
    RationalOn q (fun x => f x + g x) := by
  obtain ⟨p,s,hs,d⟩ := a
  obtain ⟨r,t,ht,e⟩ := b
  refine ⟨p*t+r*s,s*t,fun x => by rw [map_mul]; exact mul_ne_zero (hs x) (ht x),?_⟩
  intro x
  change f x + g x = _
  rw [d,e,map_add,map_mul,map_mul,map_mul]
  field_simp [hs x,ht x]

theorem mul (a : RationalOn q f) (b : RationalOn q g) :
    RationalOn q (fun x => f x * g x) := by
  obtain ⟨p,s,hs,d⟩ := a
  obtain ⟨r,t,ht,e⟩ := b
  refine ⟨p*r,s*t,fun x => by rw [map_mul]; exact mul_ne_zero (hs x) (ht x),?_⟩
  intro x
  change f x * g x = _
  rw [d,e,map_mul,map_mul,div_mul_div_comm]

theorem neg (a : RationalOn q f) : RationalOn q (fun x => -f x) := by
  obtain ⟨p,s,hs,d⟩ := a
  exact ⟨-p,s,hs,fun x => by change -f x = _; rw [d,map_neg,neg_div]⟩

theorem sub (a : RationalOn q f) (b : RationalOn q g) :
    RationalOn q (fun x => f x - g x) :=
  (a.add b.neg).congr fun x => (sub_eq_add_neg _ _).symm

theorem inv (a : RationalOn q f) (n : ∀ x, f x ≠ 0) : RationalOn q (fun x => (f x)⁻¹) := by
  obtain ⟨p,s,hs,d⟩ := a
  refine ⟨s,p,fun x h => n x ?_,fun x => by change (f x)⁻¹ = _; rw [d,inv_div]⟩
  rw [d,h,zero_div]

theorem div (a : RationalOn q f) (b : RationalOn q g) (n : ∀ x, g x ≠ 0) :
    RationalOn q (fun x => f x / g x) :=
  (a.mul (b.inv n)).congr fun x => (div_eq_mul_inv _ _).symm

theorem pow (a : RationalOn q f) (n : ℕ) : RationalOn q (fun x => f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using! constant q 1
  | succ n ih => simpa only [pow_succ] using! ih.mul a

theorem eval {J : Type*} {Z : X → J → ℂ}
    (hz : ∀ j, RationalOn q (fun x => Z x j)) (P : MvPolynomial J ℂ) :
    RationalOn q (fun x => MvPolynomial.eval (Z x) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using! constant q c
  | add p r hp hr => simpa only [map_add] using! hp.add hr
  | mul_X p i hp => simpa only [map_mul,MvPolynomial.eval_X] using! hp.mul (hz i)

end RationalOn

namespace RawRegular
variable (n : ℕ)
local notation "X₀" => Ordered (n+3)
def rawCoordinates (m : ℕ) (x : Ordered m) : RawSlot m → ℂ :=
  Sum.elim x.1.val (fun i => (x.2 i).val)

local notation "raw₀" => (rawCoordinates (n+3))

theorem position (i : Fin (n+3)) :
    RationalOn raw₀ (fun x : X₀ => x.1.val i) :=
  RationalOn.coordinate _ (Sum.inl i)

theorem frame (i : Fin (n+3)) :
    RationalOn raw₀ (fun x : X₀ => (x.2 i).val) :=
  RationalOn.coordinate _ (Sum.inr i)

theorem pole : RationalOn raw₀ (fun x : X₀ => poleOf x) :=
  ((position n _).sub (position n _)).div ((position n _).sub (position n _))
    (fun x => sub_ne_zero.mpr (raw_distinct x).2.1)

theorem scale : RationalOn raw₀ (fun x : X₀ => scaleOf x) :=
  (pole n).mul ((position n _).sub (position n _))

theorem normalPosition (i : Fin (n+2)) :
    RationalOn raw₀ (fun x : X₀ => normalized x i) :=
  (pole n).add ((scale n).div ((position n _).sub (position n _)) (fun x => raw_succ_ne x i))

theorem normalFrame (i : Fin (n+3)) :
    RationalOn raw₀ (fun x : X₀ => (normFrame x i).val) := by
  cases i using Fin.cases with
  | zero => exact (frame n 0).div (scale n) scale_ne
  | succ i =>
    refine ((frame n i.succ).mul
      ((scale n).neg.div (((position n i.succ).sub (position n 0)).pow 2)
        (fun x => pow_ne_zero _ (raw_succ_ne x i)))).congr ?_
    intro x
    exact (normFrame_formula x i).symm

theorem readings (i : SphericalChart.Coordinates.Ind n) :
    RationalOn raw₀ (fun x : X₀ => SphericalChart.Coordinates.readings (norm x) i) := by
  cases i with
  | inl j => exact normalPosition n j.succ.succ
  | inr j => exact normalFrame n j

theorem evalNormalized (a : SphericalChart.Coordinates.Ring n) :
    RationalOn raw₀ (fun x : X₀ => SphericalChart.Coordinates.evalAt (norm x) a) := by
  let b := SphericalChart.Coordinates.boundary n
  obtain ⟨k,u,hd⟩ := IsLocalization.Away.surj b a
  have eq (x : X₀) : SphericalChart.Coordinates.evalAt (norm x) a =
      aeval (SphericalChart.Coordinates.readings (norm x)) u /
        (aeval (SphericalChart.Coordinates.readings (norm x)) b)^k := by
    apply (eq_div_iff (pow_ne_zero _ (SphericalChart.Coordinates.readings_allowed (norm x)))).mpr
    have e := congrArg (SphericalChart.Coordinates.evalAt (norm x)) hd
    simpa only [map_mul,map_pow,SphericalChart.Coordinates.evalAt_carrier] using! e
  have d (x : X₀) : MvPolynomial.eval (SphericalChart.Coordinates.readings (norm x)) b ^ k ≠ 0 :=
    pow_ne_zero _ (SphericalChart.Coordinates.readings_allowed (norm x))
  exact (((RationalOn.eval (readings n) u).div
    ((RationalOn.eval (readings n) b).pow k) d).congr fun x => (eq x).symm)

theorem evalTensor (y : Special.SL (Fin (n+3))) (a : Algebraic.Ring n) :
    RationalOn raw₀ (fun x : X₀ => Algebraic.eval (norm x,y) a) := by
  induction a using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using! RationalOn.constant raw₀ 0
  | tmul a b => simpa only [eval_tmul] using!
      (evalNormalized n a).mul (RationalOn.constant raw₀ (Algebraic.evalR y b))
  | add a b ha hb => simpa only [map_add] using! ha.add hb

end RawRegular

theorem plate_regular_pullback {m : ℕ} (h : 3 ≤ m) (P : Subgroup (Geo.Perm m))
    (y : Special.SL (Fin m)) (b : (plate m h P).A) :
    RationalOn (RawRegular.rawCoordinates m)
      (fun x : Ordered m => (plate m h P).read ((byLength m h).normalize x,y) b) := by
  have hn : m-3+3=m := by omega
  generalize hh : m-3 = n at hn
  subst m
  change RationalOn (RawRegular.rawCoordinates (n+3))
    (fun x : Ordered (n+3) => Algebraic.eval (norm x,y) b)
  exact RawRegular.evalTensor n y b

variable {α : Type*} (p : List α) (h : 3 ≤ p.length)
variable (y : Special.SL (Fin p.length))

theorem invariant_regular_pullback (b : invariantRing p h) :
    RationalOn (rawPoint p) (fun x : Ordered p.length =>
      sphereInvariantHomeo p h (affineArcMap p h y x) b) := by
  refine (plate_regular_pullback h (young p.get) y b.val).congr ?_
  intro x
  change _ = sphereInvariantHomeo p h
    (sphereProject p h ((byLength p.length h).normalize x,y)) b
  rw [sphereInvariantHomeo_on]
  rfl

theorem invariant_regular_ratio (b : invariantRing p h) :
    ∃ a d : MvPolynomial (RawSlot p.length) ℂ,
      (∀ x : Ordered p.length, MvPolynomial.eval (rawPoint p x) d ≠ 0) ∧
      ∀ x : Ordered p.length, sphereInvariantHomeo p h (affineArcMap p h y x) b =
        MvPolynomial.eval (rawPoint p x) a / MvPolynomial.eval (rawPoint p x) d :=
  invariant_regular_pullback p h y b



variable {Z Q I : Type*} [TopologicalSpace Z] [TopologicalSpace Q] [Finite I]
variable (J : Z → Q) (π : C({u : I → ℂ // u ≠ 0},Q))
variable (j : C(SphereSpace p h,Z))

/-- Regular functions on the framed spherical quotient give projective coordinates for the
compactification map. -/
structure RegularProjectiveCoordinates where
  num : I → invariantRing p h
  den : I → invariantRing p h
  good : ∀ x i, invariantEval p h (den i) x ≠ 0
  read : ∀ x : SphereSpace p h,
    ∃ ne : (fun i => invariantEval p h (num i) x / invariantEval p h (den i) x) ≠ 0,
      J (j x) = π ⟨_,ne⟩

namespace RegularProjectiveCoordinates

def ofRegular (num : I → invariantRing p h)
    (read : ∀ x : SphereSpace p h, ∃ ne : (fun i => invariantEval p h (num i) x) ≠ 0,
      J (j x) = π ⟨_,ne⟩) :
    RegularProjectiveCoordinates p h J π j where
  num := num
  den := fun _ => 1
  good x i := by unfold invariantEval; rw [map_one]; exact one_ne_zero
  read x := by simpa only [invariantEval, map_one, div_one] using! read x

theorem affine (D : RegularProjectiveCoordinates p h J π j) :
    Nonempty (AffineProjectiveCoordinates p h y J π j) := by
  have Q (i : I) : RationalOn (rawPoint p) (fun x : Ordered p.length =>
      invariantEval p h (D.num i) (affineArcMap p h y x) /
        invariantEval p h (D.den i) (affineArcMap p h y x)) :=
    (invariant_regular_pullback p h y (D.num i)).div
      (invariant_regular_pullback p h y (D.den i))
      (fun x => D.good (affineArcMap p h y x) i)
  choose a d good e using Q
  refine ⟨⟨a,d,fun x i => good i x,?_⟩⟩
  intro x
  obtain ⟨ne,eq⟩ := D.read (affineArcMap p h y x)
  have E := funext (fun i => e i x)
  have ne' := E ▸ ne
  exact ⟨ne',eq.trans (congrArg π (Subtype.ext E))⟩

theorem seen (D : RegularProjectiveCoordinates p h J π j)
    (hj : Topology.IsClosedEmbedding J)
    (hπ : ∀ (u : I → ℂ) (hu : u ≠ 0) (a : ℂ) (ha : a ≠ 0),
      π ⟨a • u, smul_ne_zero ha hu⟩ = π ⟨u, hu⟩) :
    LocalSystems.Edge.Seen j (sphereBase p h y)
      (Group.conjugatesOfSet (framedSpherePush p h y '' tested p)) := by
  obtain ⟨E⟩ := D.affine p h y J π j
  exact E.seen p h y J π j hj hπ

end RegularProjectiveCoordinates

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Algebraic
