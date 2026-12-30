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

public import LeanK6.Moduli.UniversalCurve.Representability.Tangent

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter

open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}

namespace Universal

open TrivSqZeroExt Data.Moving

variable {d : Data m S.unop} (C : Seam d) (e : C.t = 0)

def node : AffineFiber (S:=S) d :=
  embed d (Data.Moving.point
    (show C.Chart from ⟨0,0,(mul_zero _).trans e.symm,by simp,by simp⟩).point)

theorem node_coordinates : NodeAt (node (S:=S) C e) C 0 0 :=
  (node_embed C _ _ _).mpr ⟨Seam.Chart.high _,Seam.Chart.low _⟩

theorem node_unique_zero {p : AffineFiber (S:=S) d} (h : NodeAt p C 0 0) :
    p = node C e :=
  node_unique ⟨by simp,by simp⟩ h (node_coordinates C e)

def jet (u v : S.unop) : AffineFiber (S:=dual S) (overDual d) :=
  embed _ (Data.Moving.point (C.deform e u v).point)

theorem jet_at (u v : S.unop) :
    NodeAt (jet C e u v) (C.pull (inlHom S.unop S.unop)) (inr u) (inr v) :=
  (node_embed (S:=dual S) (C.pull (inlHom S.unop S.unop)) (C.deform e u v).point _ _).mpr
    ⟨(C.deform e u v).high,(C.deform e u v).low⟩

theorem jet_center (u v : S.unop) :
    Universal.center (S:=S) (jet C e u v) = node C e := by
  apply node_unique_zero
  exact (jet_at C e u v).restrict (zeroSection S)

def velocities (a : S.unop × S.unop) : TangentSpace (node (S:=S) C e) :=
  ⟨jet C e a.1 a.2,jet_center C e _ _⟩

theorem node_lifts (x : TangentSpace (node (S:=S) C e)) :
    ∃ a : S.unop × S.unop, x = velocities C e a := by
  have h : NodeAt (Universal.center (S:=S) x.val) C 0 0 := x.property.symm ▸ node_coordinates C e
  obtain ⟨u,l⟩ := lift_finite (S:=S) x.val C.top _ h.1
  obtain ⟨v,r⟩ := lift_reciprocal (S:=S) x.val C.bottom _ h.2
  rw [inl_zero,zero_add] at l r
  exact ⟨(u,v),Subtype.ext (node_unique ⟨fun _ _ => unit_near _ _,fun _ _ => unit_near _ _⟩
    ⟨l,r⟩ (jet_at C e u v))⟩

theorem velocity_injective : Function.Injective (velocities (S:=S) C e) := by
  intro a b h
  have l := jet_at C e a.1 a.2
  have r := jet_at C e b.1 b.2
  rw [show jet C e a.1 a.2 = jet C e b.1 b.2 from congrArg Subtype.val h] at l
  have h1 := congrArg TrivSqZeroExt.snd (FiniteAt.unique l.1 r.1)
  have h2 := congrArg TrivSqZeroExt.snd (NorthAt.unique l.2 r.2)
  exact Prod.ext h1 h2

def nodeFrame : (S.unop × S.unop) ≃ TangentSpace (node (S:=S) C e) :=
  Equiv.ofBijective (velocities C e) ⟨velocity_injective C e,fun x => by
    obtain ⟨a,h⟩ := node_lifts C e x
    exact ⟨a,h.symm⟩⟩

end Universal

end LeanK6.Divisibility.RootAlgebra.Ratios
end
