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

public import LeanK6.Rigidity.Cohomology.Sphere.SpecialAlgebraic
public import LeanK6.Rigidity.Cohomology.Sphere.Affine
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.TensorProduct.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
The finite group acts freely on the product defining the spherical diagonal quotient,
as witnessed by the complex coordinate algebra.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Algebraic
open LeanK6.PeriodMaps.Sphere.Geo.Special
open Algebra.TensorProduct Set Topology
open scoped Classical TensorProduct
set_option maxHeartbeats 1570000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

abbrev FramedRing (n : ℕ) := SphericalChart.Coordinates.Ring n
abbrev SLRing (n : ℕ) := Special.Coordinates.Ring (Fin (n+3))
abbrev Ring (n : ℕ) := FramedRing n ⊗[ℂ] SLRing n
abbrev Point (n : ℕ) := Ring n →ₐ[ℂ] ℂ
abbrev Ordinary (n : ℕ) := F n × Special.SL (Fin (n+3))

abbrev left (n : ℕ) : FramedRing n →ₐ[ℂ] Ring n := Algebra.TensorProduct.includeLeft
abbrev right (n : ℕ) : SLRing n →ₐ[ℂ] Ring n := Algebra.TensorProduct.includeRight

theorem smooth (n : ℕ) : Algebra.Smooth ℂ (Ring n) := by
  have := SphericalChart.Coordinates.smooth n
  have := Special.Coordinates.smooth (Fin (n+3))
  have : Algebra.Smooth (FramedRing n) (Ring n) :=
    Algebra.Smooth.baseChange (R:=ℂ) (A:=SLRing n) (B:=FramedRing n)
  exact Algebra.Smooth.comp ℂ (FramedRing n) (Ring n)

abbrev evalL {n : ℕ} (x : F n) : FramedRing n →ₐ[ℂ] ℂ := SphericalChart.Coordinates.evalAt x
abbrev evalR {n : ℕ} (y : Special.SL (Fin (n+3))) : SLRing n →ₐ[ℂ] ℂ :=
  Special.Coordinates.eval (Fin (n+3)) y

def eval {n : ℕ} (x : Ordinary n) : Point n :=
  Algebra.TensorProduct.lift (evalL x.1) (evalR x.2) (fun _ _ => mul_comm _ _)

@[simp] theorem eval_tmul {n : ℕ} (x : Ordinary n) (a : FramedRing n) (b : SLRing n) :
    eval x (a ⊗ₜ[ℂ] b) = evalL x.1 a * evalR x.2 b := rfl

@[simp] theorem eval_comp_left {n : ℕ} (x : Ordinary n) : (eval x).comp (left n) = evalL x.1 :=
  Algebra.TensorProduct.lift_comp_includeLeft ..
@[simp] theorem eval_comp_right {n : ℕ} (x : Ordinary n) : (eval x).comp (right n) = evalR x.2 :=
  AlgHom.ext (fun b => by
    change eval x ((1:FramedRing n) ⊗ₜ[ℂ] b) = evalR x.2 b
    rw [eval_tmul,map_one,one_mul])

def recover {n : ℕ} (u : Point n) : Ordinary n :=
  (SphericalChart.Coordinates.recover (u.comp (left n)),
    Special.Coordinates.realize (Fin (n+3)) (u.comp (right n)))

def complexPoints (n : ℕ) : Ordinary n ≃ Point n where
  toFun := eval
  invFun := recover
  left_inv x := by
    apply Prod.ext
    · change SphericalChart.Coordinates.recover ((eval x).comp (left n)) = _
      rw [eval_comp_left,SphericalChart.Coordinates.recover_evalAt]
    · change (Special.Coordinates.complexPoints (Fin (n+3))).symm ((eval x).comp (right n)) = _
      rw [eval_comp_right]
      exact (Special.Coordinates.complexPoints (Fin (n+3))).symm_apply_apply _
  right_inv u := by
    apply Algebra.TensorProduct.ext
    · rw [eval_comp_left]
      exact SphericalChart.Coordinates.evalAt_recover _
    · change (eval (recover u)).comp (right n) = _
      rw [eval_comp_right]
      exact (Special.Coordinates.complexPoints (Fin (n+3))).apply_symm_apply _

instance pointTopology (n : ℕ) : TopologicalSpace (Point n) :=
  TopologicalSpace.induced (fun u : Point n => fun z : Ring n => u z) inferInstance

theorem coordinate_cont {n : ℕ} (z : Ring n) : Continuous (fun u : Point n => u z) :=
  (continuous_apply z).comp continuous_induced_dom

theorem evaluation_cont {n : ℕ} (z : Ring n) : Continuous (fun x : Ordinary n => eval x z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    simpa only [eval_tmul] using!
      ((SphericalChart.Coordinates.reading_regular_cont a).comp continuous_fst).mul
      ((Special.Coordinates.evaluation_cont (Fin (n+3)) b).comp continuous_snd)
  | add a b ha hb => simpa only [map_add] using! ha.add hb

def complexHomeo (n : ℕ) : Ordinary n ≃ₜ Point n where
  toEquiv := complexPoints n
  continuous_toFun := continuous_induced_rng.mpr (continuous_pi evaluation_cont)
  continuous_invFun := by
    apply Continuous.prodMk
    · exact (SphericalChart.Coordinates.complexHomeo n).symm.continuous.comp
        (continuous_induced_rng.mpr (continuous_pi (fun a => coordinate_cont (left n a))))
    · exact (Special.Coordinates.complexHomeo (Fin (n+3))).symm.continuous.comp
        (continuous_induced_rng.mpr (continuous_pi (fun a => coordinate_cont (right n a))))

def translate (n : ℕ) (g : Geo.Perm (n+3)) : Ring n ≃ₐ[ℂ] Ring n :=
  Algebra.TensorProduct.congr (SphericalChart.Coordinates.action n g)
    (Special.Coordinates.action (Fin (n+3)) g)

@[simp] theorem translate_tmul (n : ℕ) (g : Geo.Perm (n+3)) (a : FramedRing n) (b : SLRing n) :
    translate n g (a ⊗ₜ[ℂ] b) =
      SphericalChart.Coordinates.action n g a ⊗ₜ[ℂ]
        Special.Coordinates.action (Fin (n+3)) g b := rfl

def action (n : ℕ) : Geo.Perm (n+3) →* (Ring n ≃ₐ[ℂ] Ring n) where
  toFun := translate n
  map_one' := by
    apply DFunLike.ext
    intro z
    change translate n 1 z = z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      rw [translate_tmul,map_one,map_one]
      rfl
    | add x y hx hy => rw [map_add,hx,hy]
  map_mul' g t := by
    apply DFunLike.ext
    intro z
    change translate n (g*t) z = translate n g (translate n t z)
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      rw [translate_tmul,translate_tmul,translate_tmul,map_mul,map_mul]
      rfl
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

theorem point_action (n : ℕ) (P : Subgroup (Geo.Perm (n+3))) (g : P) (x : Ordinary n) :
    (eval x).comp (action n g.val).toAlgHom =
      eval ((Special.sphereAction P (sphericalAction P)).move g x) := by
  apply Algebra.TensorProduct.ext'
  intro a b
  change eval x (translate n g.val (a ⊗ₜ[ℂ] b)) =
    eval (move g.val x.1, Special.sign_embed g.val⁻¹ * x.2) (a ⊗ₜ[ℂ] b)
  rw [translate_tmul,eval_tmul,eval_tmul]
  exact congrArg₂ (· * ·)
    (AlgHom.congr_fun (SphericalChart.Coordinates.action_on_points n g.val x.1) a)
    (AlgHom.congr_fun (Special.Coordinates.pull_on_points (Fin (n+3)) g.val x.2) b)

theorem action_right (n : ℕ) (g : Geo.Perm (n+3)) (b : SLRing n) :
    action n g (right n b) = right n (Special.Coordinates.action (Fin (n+3)) g b) := by
  change translate n g ((1:FramedRing n) ⊗ₜ[ℂ] b) = _
  rw [translate_tmul,map_one]
  rfl

theorem no_fixed (n : ℕ) (g : Geo.Perm (n+3)) (hg : g ≠ 1) :
    Ideal.span (Set.range fun z : Ring n => action n g z - z) = ⊤ := by
  have h := congrArg (Ideal.map (right n).toRingHom)
    (Special.Coordinates.no_fixed_all (Fin (n+3)) g hg)
  rw [Ideal.map_span,Ideal.map_top] at h
  apply top_unique
  rw [←h]
  apply Ideal.span_mono
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  refine ⟨right n x,?_⟩
  change action n g (right n x)-right n x =
    right n (Special.Coordinates.action (Fin (n+3)) g x-x)
  rw [action_right,map_sub]

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Algebraic
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Algebraic
open LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts
open scoped Classical
set_option maxHeartbeats 1280000
set_option maxRecDepth 4900
set_option synthInstance.maxHeartbeats 150000
set_option linter.unusedSectionVars false

def framedFor (m : ℕ) (h : 3≤m) (P : Subgroup (Geo.Perm m)) :
    Endpoint.Action P (byLength m h).Space where
  move g := (byLength m h).action.move g.val
  mul g b x := (byLength m h).action.mul g.val b.val x
  one := (byLength m h).action.one

@[instance_reducible] def characterTopology (R : Type) [CommRing R] [Algebra ℂ R] :
    TopologicalSpace (R →ₐ[ℂ] ℂ) :=
  TopologicalSpace.induced (fun x : R →ₐ[ℂ] ℂ => fun z : R => x z) inferInstance

/-- Coordinate ring of the free decorated action on framed spherical configurations. -/
structure Plate (m : ℕ) (h : 3≤m) (P : Subgroup (Geo.Perm m)) where
  A : Type
  [ring : CommRing A]
  [alg : Algebra ℂ A]
  smooth : Algebra.Smooth ℂ A
  action : P →* (A ≃ₐ[ℂ] A)
  read : @Homeomorph ((byLength m h).Space × Special.SL (Fin m)) (A →ₐ[ℂ] ℂ) _
    (characterTopology A)
  equivariant : ∀ (g : P) x,
    (read x).comp (action g).toAlgHom = read ((Special.sphereAction P (framedFor m h P)).move g x)
  free : ∀ g : P, g ≠ 1 → Ideal.span (Set.range fun a : A => action g a - a) = ⊤

attribute [instance] Plate.ring Plate.alg

def plate (m : ℕ) (h : 3≤m) (P : Subgroup (Geo.Perm m)) : Plate m h P := by
  have hn : m-3+3=m := by omega
  generalize hN : m-3 = n at hn
  subst m
  exact { A := Ring n
          smooth := smooth n
          action := (action n).comp P.subtype
          read := by change Ordinary n ≃ₜ Point n; exact complexHomeo n
          equivariant := by
            intro g x
            exact point_action n P g x
          free := fun g neq => no_fixed n g.val fun e => neq (Subtype.ext e) }

theorem framedFor_list {α : Type*} (p : List α) (h : 3≤p.length) :
    framedFor p.length h (young p.get) = lengthAction p h := rfl

def plateFor {α : Type*} (p : List α) (h : 3≤p.length) :
    Plate p.length h (young p.get) :=
  plate p.length h (young p.get)

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Algebraic
end
