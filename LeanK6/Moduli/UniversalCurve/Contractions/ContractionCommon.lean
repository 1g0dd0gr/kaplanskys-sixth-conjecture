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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionTransfer

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered

namespace Contraction

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {m : ℕ}

namespace Axis

theorem Linked.congr {D E : Distance m} {x : Axis R D} {y : Axis R E}
    {u v u' v' : Homogeneous R} (h : x.Linked y u v)
    (hu : u.Agree u') (hv : v.Agree v') : x.Linked y u' v' := by
  obtain ⟨P,hP,e,g⟩ := h
  exact ⟨P,hP,e,Form.congr g hu hv⟩

end Axis

namespace Patch

variable {P : Patch m R} {Q : Patch m S} {H : Patch m T}
variable {D E : Distance m} {f : R →+* T} {g : S →+* T}
variable {a : P.Needle} {b : Q.Needle} {c d : H.Needle}

theorem common (ha : P.admissible D a) (hb : Q.admissible E b)
    {F : P.Restriction H f a c} {G : Q.Restriction H g b d}
    (h : F.compatible) (k : G.compatible) :
    ((P.axis ha).push f).Linked ((Q.axis hb).push g)
      ((P.value ha).push f) ((Q.value hb).push g) := by
  obtain ⟨x,_,hx,kx⟩ := h.transfer _ (a.pencil_pole P.acyclic)
  obtain ⟨y,_,hy,ky⟩ := k.transfer _ (b.pencil_pole Q.acyclic)
  let p := P.chart (z:=(a.pencil P.acyclic).z) ha
  let q := Q.chart (z:=(b.pencil Q.acyclic).z) hb
  have e := Pencil.axes (a:=p.push f) (b:=q.push g) x y H.acyclic H.marks hx hy H.point
  have h' := e.congr ((p.push f).normalize.congr kx) ((q.push g).normalize.congr ky)
  rw [Chart.push_axis,Chart.push_axis,Chart.push_normalize,Chart.push_normalize,
    ← Change.push_act,← Change.push_act] at h'
  exact h'

def Common (a : P.Needle) (b : Q.Needle) (f : R →+* T) (g : S →+* T) : Prop :=
  ∃ (H : Patch m T) (c d : H.Needle) (F : P.Restriction H f a c) (G : Q.Restriction H g b d),
    F.compatible ∧ G.compatible

theorem Common.linked (h : Common (P:=P) (Q:=Q) a b f g)
    (ha : P.admissible D a) (hb : Q.admissible E b) :
    ((P.axis ha).push f).Linked ((Q.axis hb).push g)
      ((P.value ha).push f) ((Q.value hb).push g) := by
  obtain ⟨H,c,d,F,G,h,k⟩ := h
  exact common ha hb h k

end Patch

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
