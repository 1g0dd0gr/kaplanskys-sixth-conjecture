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

public import Mathlib.Tactic.LinearCombination
public import LeanK6.Rigidity.Cohomology.Sphere.Algebraic
public import LeanK6.Rigidity.Cohomology.Sphere.Sites
public import LeanK6.Rigidity.Cohomology.Sphere.Quotient
public import LeanK6.Rigidity.Cohomology.Sphere.ArcPower
public import LeanK6.Rigidity.Cohomology.Sphere.SimpleRoot
public import LeanK6.Rigidity.Cohomology.Sphere.Discriminant

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
The framed position and tangent readings are single regular functions on the upstairs
affine coordinate algebra.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Algebraic
open LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts
open Topology
open scoped Classical
set_option maxHeartbeats 1260000
set_option maxRecDepth 4900
set_option synthInstance.maxHeartbeats 154000
set_option linter.unusedSectionVars false

def pointTerm (n : ℕ) (i : Fin (n+2)) : FramedRing n :=
  Fin.cases 0 (Fin.cases 1 (fun j => SphericalChart.Coordinates.coord n (.inl j))) i

def tangentTerm (n : ℕ) (i : Option (Fin (n+2))) : FramedRing n :=
  SphericalChart.Coordinates.coord n (.inr ((finSuccEquiv (n+2)).symm i))

theorem read_pointTerm (n : ℕ) (i : Fin (n+2)) (x : Ordinary n) :
    complexHomeo n x (left n (pointTerm n i)) = x.1.1.val i := by
  change ((eval x).comp (left n)) (pointTerm n i) = _
  rw [eval_comp_left]
  have e : SphericalChart.Coordinates.evalAt x.1 (pointTerm n i) =
      SphericalChart.Coordinates.positions (SphericalChart.Coordinates.readings x.1) i := by
    cases i using Fin.cases with
    | zero => exact map_zero _
    | succ i =>
      cases i using Fin.cases with
      | zero => exact map_one _
      | succ i => exact SphericalChart.Coordinates.evalAt_coord _ _
  exact e.trans (congrFun (SphericalChart.Coordinates.readings_positions x.1) i)

theorem read_tangentTerm (n : ℕ) (i : Option (Fin (n+2))) (x : Ordinary n) :
    complexHomeo n x (left n (tangentTerm n i)) = (x.1.2 ((finSuccEquiv (n+2)).symm i)).val := by
  change ((eval x).comp (left n)) (tangentTerm n i) = _
  rw [eval_comp_left]
  exact SphericalChart.Coordinates.evalAt_coord _ _

def RegularOn {m : ℕ} {h : 3≤m} {P : Subgroup (Geo.Perm m)} (E : Plate m h P)
    (c : (byLength m h).Space → ℂ) : Prop :=
  ∃ b : E.A, ∀ x : (byLength m h).Space × Special.SL (Fin m), E.read x b = c x.1

theorem regular_pos (m : ℕ) (h : 3≤m) (P : Subgroup (Geo.Perm m))
    (i : Fin ((sites m h).n+2)) : RegularOn (plate m h P) ((sites m h).pos i) := by
  have e : m-3+3=m := by omega
  generalize hn : m-3=n at e
  subst m
  change ∃ b : Ring n, ∀ x : Ordinary n, complexHomeo n x b = x.1.1.val i
  exact ⟨left n (pointTerm n i),read_pointTerm n i⟩

theorem regular_tangent (m : ℕ) (h : 3≤m) (P : Subgroup (Geo.Perm m))
    (i : Option (Fin ((sites m h).n+2))) : RegularOn (plate m h P) ((sites m h).tangent i) := by
  have e : m-3+3=m := by omega
  generalize hn : m-3=n at e
  subst m
  change ∃ b : Ring n, ∀ x : Ordinary n,
    complexHomeo n x b = (x.1.2 ((finSuccEquiv (n+2)).symm i)).val
  exact ⟨left n (tangentTerm n i),read_tangentTerm n i⟩

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Algebraic
end

/-!
Pullbacks of invariant regular functions control the coordinates of a lifted punctured
arc.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Algebraic
open LeanK6.SphereDescent
open LeanK6.OrbitCoefficientGerms
open LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts
open Set Filter Metric Topology Polynomial
open scoped Classical Polynomial BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 172000
set_option linter.unusedSectionVars false

variable {α : Type*} (p : List α) (h : 3≤p.length)

abbrev P := young p.get
abbrev Sheet := plateFor p h

def seen (f : CoverArc p h) (b : invariantRing p h) (z : ℂ) : ℂ :=
  sphereInvariantHomeo p h (f (extendHole z)) b

def reading (x : TopSheet p h) (b : (Sheet p h).A) : ℂ := (Sheet p h).read x b

def observed (f : UpArc p h) (b : (Sheet p h).A) (z : ℂ) : ℂ :=
  reading p h (f (extendHole z)) b

theorem seen_on_sheet (x : TopSheet p h) (b : invariantRing p h) :
    sphereInvariantHomeo p h (sphereProject p h x) b=reading p h x b.val :=
  AlgHom.congr_fun (sphereInvariantHomeo_on p h x) b

theorem seen_orbitCoeff (b : (Sheet p h).A) (k : ℕ) (x : TopSheet p h) :
    (∏ g : P p, (X-C (reading p h x ((Sheet p h).action g b))) : ℂ[X]).coeff k =
      sphereInvariantHomeo p h (sphereProject p h x) ((orbitPoly (Sheet p h).action b).coeff k) := by
  let w := (Sheet p h).read x
  let q := orbitPoly (Sheet p h).action b
  have e : ((q.map (fixed (Sheet p h).action).val.toRingHom).map w.toRingHom) =
      ∏ g : P p, (X-C (w ((Sheet p h).action g b))) := by
    rw [orbitPoly_map,Polynomial.map_prod]
    simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
    rfl
  have f := congrArg (fun v : ℂ[X] => v.coeff k) e
  rw [seen_on_sheet]
  simpa only [Polynomial.coeff_map] using! f.symm

theorem regular_orbitCoeff (c : C(MarksAt p h,ℂ))
    (b : (Sheet p h).A) (reg : ∀ x : TopSheet p h, reading p h x b=c x.1)
    (i : Fin (Fintype.card (P p))) (s : SphereSpace p h) :
    orbitCoeff (P p) (lengthAction p h) c i s =
      sphereInvariantHomeo p h s ((orbitPoly (Sheet p h).action b).coeff i.val) := by
  let D := Special.sphereDeck (P p) (lengthAction p h)
  obtain ⟨x,rfl⟩ := D.onto s
  change (orbitPolynomial (P p) (lengthAction p h) c x.1).coeff i.val =
    sphereInvariantHomeo p h (sphereProject p h x) _
  rw [←seen_orbitCoeff]
  unfold orbitPolynomial
  apply congrArg (fun q : ℂ[X] => q.coeff i.val)
  apply Finset.prod_congr rfl
  intro g _
  apply congrArg (fun q : ℂ[X] => X - q)
  have e := AlgHom.congr_fun ((Sheet p h).equivariant g x) b
  exact congrArg Polynomial.C ((reg ((Special.sphereAction (P p) (lengthAction p h)).move g x)).symm.trans e.symm)

theorem controlled_meromorphic_coeff (f : CoverArc p h) (c : C(MarksAt p h,ℂ))
    (reg : RegularOn (Sheet p h) c)
    (mer : ∀ b : invariantRing p h, MeromorphicAt (seen p h f b) 0) :
    ∀ i, MeromorphicAt (fun t => orbitCoeff (P p) (lengthAction p h) c i (f (extendHole t))) 0 := by
  obtain ⟨b,e⟩ := reg
  intro i
  have hh := mer ((orbitPoly (Sheet p h).action b).coeff i.val)
  have eq : (fun t => orbitCoeff (P p) (lengthAction p h) c i (f (extendHole t))) =
      seen p h f ((orbitPoly (Sheet p h).action b).coeff i.val) :=
    funext (fun z => regular_orbitCoeff p h c b e i (f (extendHole z)))
  rwa [eq]

theorem extendHole_cont {t : ℂ} (ht : t∈SNC.window true) : ContinuousAt extendHole t := by
  have u : IsOpen (SNC.window true) := SNC.window_open true
  have ind : IsInducing (Subtype.val : SNC.Hole → ℂ) := IsInducing.subtypeVal
  apply ind.continuousAt_iff.mpr
  change ContinuousAt (fun z : ℂ => (extendHole z).val) t
  have e : (fun z => (extendHole z).val) =ᶠ[𝓝 t] id := by
    filter_upwards [u.mem_nhds ht] with z hz
    simp [extendHole,hz]
  exact continuousAt_id.congr e.symm

theorem observed_cont (f : UpArc p h) (b : (Sheet p h).A) {t : ℂ}
    (ht : t∈SNC.window true) : ContinuousAt (observed p h f b) t :=
  ((char_eval_cont b).comp ((Sheet p h).read.continuous.comp f.continuous)).continuousAt.comp
    (extendHole_cont ht)

theorem coeff_analytic (f : CoverArc p h)
    (an : ∀ (b : invariantRing p h) (t : SNC.Hole), AnalyticAt ℂ (seen p h f b) t.val)
    (r : ℕ) [NeZero r] (g : UpArc p h)
    (lift : ∀ t, sphereProject p h (g t) = f (SNC.power r true t))
    (b : (Sheet p h).A) (k : ℕ) {t : ℂ} (ht : t ∈ SNC.window true) :
    AnalyticAt ℂ (fun z => (∏ j : P p, (X-C (observed p h g ((Sheet p h).action j b) z)) : ℂ[X]).coeff k) t := by
  let c := (orbitPoly (Sheet p h).action b).coeff k
  have hx : t^r ∈ SNC.window true := (SNC.window_power_iff r true t).mpr ht
  have at_pow : AnalyticAt ℂ (seen p h f c) (t^r) := an c ⟨t^r,hx⟩
  have power_an : AnalyticAt ℂ (fun z : ℂ => z^r) t := analyticAt_id.fun_pow r
  have han : AnalyticAt ℂ (fun z : ℂ => seen p h f c (z^r)) t := AnalyticAt.comp (f:=fun z : ℂ => z^r) (x:=t) at_pow power_an
  apply han.congr
  apply EventuallyEq.symm
  filter_upwards [(SNC.window_open true).mem_nhds ht] with z hz
  change (∏ j : P p, (X-C (reading p h (g (extendHole z)) ((Sheet p h).action j b))) : ℂ[X]).coeff k
    = seen p h f c (z^r)
  rw [seen_orbitCoeff,lift]
  have e : SNC.power r true (extendHole z) = extendHole (z^r) := by
    let z' : SNC.Hole := ⟨z,hz⟩
    rw [show extendHole z = z' from extend_val z']
    exact (extend_val (SNC.power r true z')).symm
  rw [e]
  rfl

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Algebraic
end

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Algebraic
open LeanK6.SphereDescent
open Set Filter Metric Topology
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

variable {α : Type*} (p : List α) (h : 3≤p.length) (f : CoverArc p h)
  (an : ∀ (b : invariantRing p h) (t : SNC.Hole), AnalyticAt ℂ (seen p h f b) t.val)
  (r : ℕ) [NeZero r] (g : UpArc p h)
  (lift : ∀ t, sphereProject p h (g t) = f (SNC.power r true t))

private theorem acted_one (b : (Sheet p h).A) :
    (Sheet p h).action (1:P p) b = b :=
  congrArg (fun u : (Sheet p h).A ≃ₐ[ℂ] (Sheet p h).A => u b)
    (map_one (Sheet p h).action)

include an lift in
theorem analytic_simple_reading (b : (Sheet p h).A) {t : ℂ} (ht : t∈SNC.window true)
    (sep : ∀ j : P p, j≠1 →
      reading p h (g ⟨t,ht⟩) ((Sheet p h).action j b) ≠ reading p h (g ⟨t,ht⟩) b) :
    AnalyticAt ℂ (observed p h g b) t := by
  let u (j : P p) (z : ℂ) := observed p h g ((Sheet p h).action j b) z
  have fc : ∀ᶠ z in 𝓝 t, ∀ j, ContinuousAt (u j) z := by
    filter_upwards [(SNC.window_open true).mem_nhds ht] with z hz j
    exact observed_cont p h g _ hz
  have hz : extendHole t = (⟨t,ht⟩ : SNC.Hole) :=
    extend_val (⟨t,ht⟩ : SNC.Hole)
  have fs (j : P p) (hj : j≠1) : u j t ≠ u 1 t := by
    simpa only [u,observed,hz,acted_one p h b] using! sep j hj
  have q := LeanK6.SphereDescent.analytic_simple u t 1 fc fs
    (fun k => coeff_analytic p h f an r g lift b k ht)
  simpa only [u,acted_one p h b] using! q

def Separating : Prop :=
  ∀ x : TopSheet p h, ∃ b : (Sheet p h).A,
    Function.Injective (fun j : P p => reading p h x ((Sheet p h).action j b))

include an lift in
theorem observed_analytic (sep : Separating p h) (a : (Sheet p h).A) {t : ℂ}
    (ht : t∈SNC.window true) : AnalyticAt ℂ (observed p h g a) t := by
  let x := g (⟨t,ht⟩ : SNC.Hole)
  obtain ⟨b,hb⟩ := sep x
  let M := (Sheet p h).A
  let ev : M →ₐ[ℂ] ℂ := (Sheet p h).read x
  let ρ := (Sheet p h).action
  have hb' (j : P p) (hj : j≠1) : ev (ρ j b) ≠ ev b := by
    intro e
    apply hj
    apply hb
    change ev (ρ j b) = ev (ρ 1 b)
    simpa only [map_one,AlgEquiv.one_apply] using! e
  have ban := analytic_simple_reading p h f an r g lift b ht hb'
  let bad (j : P p) : ℂ := (ev a - ev (ρ j a)) / (ev (ρ j b) - ev b)
  obtain ⟨scalar,hscalar⟩ := (Set.finite_range bad).exists_notMem
  let c : M := a + algebraMap ℂ M scalar * b
  have hc (j : P p) (hj : j≠1) : ev (ρ j c) ≠ ev c := by
    intro e
    have z : ev (ρ j a) + scalar*ev (ρ j b) = ev a + scalar*ev b := by
      change ev (ρ j (a+algebraMap ℂ M scalar*b)) = ev (a+algebraMap ℂ M scalar*b) at e
      have hs : ρ j (algebraMap ℂ M scalar) = algebraMap ℂ M scalar := (ρ j).commutes scalar
      simpa only [map_add,map_mul,hs,AlgHom.commutes,Algebra.algebraMap_self_apply] using! e
    apply hscalar
    refine ⟨j,(div_eq_iff (sub_ne_zero.mpr (hb' j hj))).mpr ?_⟩
    linear_combination -z
  have can := analytic_simple_reading p h f an r g lift c ht hc
  have ab : observed p h g a = fun z => observed p h g c z - scalar*observed p h g b z := by
    funext z
    let ev' : M →ₐ[ℂ] ℂ := (Sheet p h).read (g (extendHole z))
    change ev' a = ev' (a+algebraMap ℂ M scalar*b) - scalar*ev' b
    rw [map_add,map_mul,AlgHom.commutes,Algebra.algebraMap_self_apply,add_sub_cancel_right]
  rw [ab]
  exact can.fun_sub ((analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => scalar) t).fun_mul ban)

theorem eventual_window : ∀ᶠ z in 𝓝[≠] (0:ℂ), z∈SNC.window true := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0:ℂ) one_pos)] with z ne hz
  exact ⟨by simpa [Metric.mem_ball,dist_zero_right] using! hz,fun _ => ne⟩

include an in
theorem controlled_of_regular (sep : Separating p h) (c : C(MarksAt p h,ℂ))
    (reg : RegularOn (Sheet p h) c)
    (mer : ∀ b : invariantRing p h, MeromorphicAt (seen p h f b) 0) :
    Controlled p h f c := by
  refine ⟨controlled_meromorphic_coeff p h f c reg mer,?_⟩
  intro r nz g lift
  obtain ⟨b,hb⟩ := reg
  have eq : observed p h g b = (fun z => c (g (extendHole z)).1) :=
    funext (fun z => hb (g (extendHole z)))
  rw [←eq]
  exact (eventual_window).mono fun t ht => observed_analytic p h f an r g lift sep b ht

include an in
theorem arcInput_of_invariants (sep : Separating p h)
    (mer : ∀ b : invariantRing p h, MeromorphicAt (seen p h f b) 0) :
    ArcInput p h f :=
  ⟨fun i => controlled_of_regular p h f an sep _ (regular_pos p.length h (P p) i) mer,
    fun i => controlled_of_regular p h f an sep _ (regular_tangent p.length h (P p) i) mer⟩

theorem separating_plate : Separating p h :=
  fun x => full_orbit (Sheet p h).action ((Sheet p h).read x) (Sheet p h).free

include an in
theorem invariant_arcInput (mer : ∀ b : invariantRing p h, MeromorphicAt (seen p h f b) 0) :
    ArcInput p h f :=
  arcInput_of_invariants p h f an (separating_plate p h) mer

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Algebraic
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Algebraic
open Set Filter Topology
open scoped Classical
set_option maxHeartbeats 920000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 130000
set_option linter.unusedSectionVars false

variable {α : Type*} (p : List α) (h : 3≤p.length) (f : CoverArc p h)

def GoodGerm (b : invariantRing p h) : Prop :=
  MeromorphicAt (seen p h f b) 0 ∧ ∀ t : SNC.Hole, AnalyticAt ℂ (seen p h f b) t.val

theorem goodGerm_const (a : ℂ) : GoodGerm p h f (algebraMap ℂ (invariantRing p h) a) := by
  have e : seen p h f (algebraMap ℂ (invariantRing p h) a) = fun _ => a := by
    funext z
    exact (sphereInvariantHomeo p h (f (extendHole z))).commutes a
  unfold GoodGerm
  rw [e]
  exact ⟨MeromorphicAt.const a 0,fun _ => analyticAt_const⟩

theorem goodGerm_of_ratio (b : invariantRing p h) (num den : ℂ → ℂ)
    (num0 : AnalyticAt ℂ num 0) (den0 : AnalyticAt ℂ den 0)
    (away : ∀ t : SNC.Hole, AnalyticAt ℂ num t.val ∧ AnalyticAt ℂ den t.val ∧ den t.val ≠ 0)
    (same : ∀ t : SNC.Hole, seen p h f b t.val = num t.val / den t.val) :
    GoodGerm p h f b := by
  constructor
  · apply (num0.meromorphicAt.fun_div den0.meromorphicAt).congr
    exact eventual_window.mono fun t ht => (same ⟨t,ht⟩).symm
  · intro t
    obtain ⟨a,d,non⟩ := away t
    apply (a.fun_div d non).congr
    have nh : ∀ᶠ z in 𝓝 t.val, z ∈ SNC.window true := (SNC.window_open true).mem_nhds t.property
    exact nh.mono fun z hz => (same ⟨z,hz⟩).symm

def germs : Subalgebra ℂ (invariantRing p h) where
  carrier := {b | GoodGerm p h f b}
  zero_mem' := by simpa only [map_zero] using! goodGerm_const p h f 0
  one_mem' := by simpa only [map_one] using! goodGerm_const p h f 1
  mul_mem' := fun {a b} (ha : GoodGerm p h f a) (hb : GoodGerm p h f b) => by
    show GoodGerm p h f (a*b)
    unfold GoodGerm
    have eq : seen p h f (a*b) = seen p h f a * seen p h f b :=
      funext (fun z => map_mul (sphereInvariantHomeo p h (f (extendHole z))) a b)
    rw [eq]
    exact ⟨ha.1.mul hb.1,fun t => (ha.2 t).fun_mul (hb.2 t)⟩
  add_mem' := fun {a b} (ha : GoodGerm p h f a) (hb : GoodGerm p h f b) => by
    show GoodGerm p h f (a+b)
    unfold GoodGerm
    have eq : seen p h f (a+b) = seen p h f a + seen p h f b :=
      funext (fun z => map_add (sphereInvariantHomeo p h (f (extendHole z))) a b)
    rw [eq]
    exact ⟨ha.1.add hb.1,fun t => (ha.2 t).fun_add (hb.2 t)⟩
  algebraMap_mem' := goodGerm_const p h f

theorem invariant_arcInput_generators (S : Set (invariantRing p h))
    (gen : Algebra.adjoin ℂ S=⊤)
    (localGerms : ∀ b∈S, GoodGerm p h f b) : ArcInput p h f := by
  have incl : Algebra.adjoin ℂ S ≤ germs p h f := Algebra.adjoin_le localGerms
  have ok (b : invariantRing p h) : GoodGerm p h f b :=
    incl (by rw [gen]; trivial)
  exact invariant_arcInput p h f (fun b t => (ok b).2 t) (fun b => (ok b).1)

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Algebraic
end
