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

public import LeanK6.Moduli.Stacks.GeneralForms.Transport
public import LeanK6.Moduli.Stacks.Orbifolds.Cover

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open LeanK6.PeriodMaps.Harmonic.Elliptic
open ClosedHermitianForm (coords)
open Topology Filter Metric Set
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal

namespace LeanK6.Divisibility.GeneralForms

variable {A B D : Type} [Groupoid.{0} A] [Groupoid.{0} B] [Groupoid.{0} D]

open Cochain

namespace Probe

variable {M N : Cover} (s : Model M) (E : LocalSystem (Point M)) (b : E.Z)

def primitive (p : Point M) (x : M.space) : E.fiber p := b.val _ _ (Point.edge p ⟨x⟩ 1)

def period (p : Point M) : Z (Point.rho E p) :=
  resZ (E.monodromy p) (Point.atVertex p).toMonoidHom (E.loopZ p b)

def Basic : Prop := ∀ {x y : Point M} (u : x ⟶ y), Point.finish u = x.lift → b.val _ _ u = 0

structure HarmonicPeriod : Prop where
  semisimple : E.Semisimple
  basic : Basic E b
  equation : ∀ p, s.K.Canon (Point.rho E p) (primitive E b p)

theorem unroll (h : Basic E b) {x y : Point M} (u : x ⟶ y) :
    b.val _ _ u = primitive E b x (Point.finish u) := by
  let z : Point M := ⟨Point.finish u⟩
  let g := Point.edge z y (Point.label u)
  have he : Point.edge x z 1 ≫ g = u :=
    congrArg (Point.edge x y) (one_mul (Point.label u))
  have k := b.property x z y (Point.edge x z 1) g
  rw [he,h g rfl,map_zero,add_zero] at k
  exact k

theorem primitive_prim (H : HarmonicPeriod s E b) (x : Point M) :
    s.Prim (Point.rho E x) (period E b x) (primitive E b x) := by
  refine ⟨H.equation x,fun g p => ?_⟩
  let q : Point M := ⟨p⟩
  have t := unroll E b H.basic (Point.edge x q g)
  have e : Point.edge x x g ≫ Point.edge x q 1 = Point.edge x q g :=
    congrArg (Point.edge x q) (mul_one g)
  have k := b.property x x q (Point.edge x x g) (Point.edge x q 1)
  rw [e,add_comm] at k
  exact t.symm.trans k

theorem harmonic_eq (H : HarmonicPeriod s E b) :
    b = (Point.canonical theory s).lift E H.semisimple (E.classOf b) := by
  apply Subtype.ext
  funext x y u
  change b.val x y u = s.form (Point.rho E x) (Submodule.Quotient.mk (period E b x))
    (Point.finish u) x.lift
  rw [Model.form_eq (Point.split E H.semisimple x) (primitive_prim s E b H x)]
  have z : primitive E b x x.lift = 0 := E.cocycle_id b x
  rw [z,sub_zero]
  exact unroll E b H.basic u

theorem harmonic_lift (ss : E.Semisimple) (c : E.H) :
    HarmonicPeriod s E ((Point.canonical theory s).lift E ss c) := by
  refine ⟨ss,?_,?_⟩
  · intro x y p hp
    change Point.integral theory s E c p = 0
    rw [Point.integral,hp,← theory.form_sub s _ (Point.split E ss x) _ x.lift x.lift x.lift,sub_self]
  · intro p
    obtain ⟨z,hz⟩ := Submodule.Quotient.mk_surjective _ (Point.restrict E p c)
    obtain ⟨F,hF⟩ := s.exists_prim (Point.split E ss p) z
    have eq : primitive E ((Point.canonical theory s).lift E ss c) p =
        fun q => F q - F p.lift := by
      funext q
      change s.form (Point.rho E p) (Point.restrict E p c) ((1 : M.group) • q) p.lift = _
      rw [one_smul,← hz,Model.form_eq (Point.split E ss p) hF]
    rw [eq]
    exact hF.canon.sub (ClosedHermitianForm.Canon.const _ _ _)

theorem harmonic_pull {t : Model N} (L : LocalSystem (Point N)) (c : L.Z)
    (H : HarmonicPeriod t L c) (f : Cover.Map M N) (hf : s.K.Hol t.K f.map) :
    HarmonicPeriod s (L.pull (Point.map f)) (L.pullZ (Point.map f) c) := by
  have a := Point.admissible theory s (f:=f) (t:=t) hf
  have h := harmonic_lift s (L.pull (Point.map f)) (a.semisimple L H.semisimple)
    (L.pullH (Point.map f) (L.classOf c))
  rw [a.pull L H.semisimple] at h
  exact (congrArg (fun b => HarmonicPeriod s (L.pull (Point.map f)) (L.pullZ (Point.map f) b))
    (harmonic_eq t L c H).symm).mp h

end Probe

end LeanK6.Divisibility.GeneralForms
end
