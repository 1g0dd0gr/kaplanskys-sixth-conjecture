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
public import LeanK6.LinkInvariants.Embeddings.Mesh

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.Spatial

open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.LinkPosition

variable {C : Type*} {n : ℕ}

open LeanK6.Statements.Links Set Filter Topology

variable {A : Type} [NeZero n] [Finite C] {v : C → Fin n → E3}

def Presents (p : Polygon v) (color : C → A) (k : C → ℤ) (J : FramedLink A) : Prop :=
  ∃ es, ∃ D : Tangle A .empty .empty, ∃ log, Sweep p es ∧
    Twisted (cycle C n) (xCoord v) (yCoord v) (zCoord v) (along n color) (offsets n k)
      es [] [] D log ∧ J = Quot.mk Isotopic D

variable {p : Polygon v} {color : C → A} {k : C → ℤ} {J : FramedLink A}

theorem Polygon.presents (p : Polygon v) (color : C → A) (k : C → ℤ) :
    Presents p color k (p.link color k) :=
  ⟨p.events,_,_,p.swept,p.swept.twist color k,rfl⟩

theorem Presents.eq (a : Presents p color k J) : J = p.link color k := by
  obtain ⟨es,D,log,T,H,rfl⟩ := a
  exact congrArg (Quot.mk Isotopic) (H.determined (T.twist color k))

theorem Presents.forget (a : Presents p color k J) :
    Framing.forget J = Framing.forget (p.plain color) :=
  (congrArg Framing.forget a.eq).trans (p.forget color k)

theorem Presents.zero (a : Presents p color 0 J) : J = p.plain color :=
  a.eq.trans (p.link_zero color)

theorem Presents.empty [IsEmpty C] (a : Presents p color k J) : J = FramedLink.none A :=
  a.eq.trans (p.link_empty color k)

theorem Presents.certificate (a : Presents p color k J) :
    ∃ es, ∃ D : Tangle A .empty .empty, ∃ log, Sweep p es ∧
      Twisted (cycle C n) (xCoord v) (yCoord v) (zCoord v) (along n color) (offsets n k)
        es [] [] D log ∧ J = Quot.mk Isotopic D ∧
      Framing.Same D (p.plainDiagram color) ∧
      ∀ c, (∃! e, Entry (cycle C n) (yCoord v) es (c,0) e) ∧
        onComponent id (c,0) log = curlSigns (k c) ∧
        (∀ j : Fin n, j ≠ 0 → onComponent id (c,j) log = []) ∧
        winding (onComponent Prod.fst c log) = k c := by
  refine ⟨p.events,p.adjust color k,p.log color k,p.swept,p.swept.twist color k,a.eq,
    p.same color k,?_⟩
  exact fun c => ⟨p.swept.entry _,p.log_first color k c,
    fun _ hj => p.log_other color k c hj,p.log_winding color k c⟩

theorem Polygon.presentation (p : Polygon v) (color : C → A) (k : C → ℤ) :
    ∃! J : FramedLink A, Presents p color k J :=
  ⟨p.link color k,p.presents color k,fun _ a => a.eq⟩

theorem Polygon.empty_presentation [IsEmpty C] (p : Polygon v) (color : C → A) (k : C → ℤ) :
    Presents p color k (FramedLink.none A) :=
  p.link_empty color k ▸ p.presents color k

variable [TopologicalSpace C] {L : SphereLink C} {F : SphereFraming L}
  {S : Stereo} {h : L.Avoids S} {δ : ℝ} {w : C → Fin n → E3}

theorem Band.links (b : Band F S h δ v w) :
    ∃ B : AmbientIsotopy S3, F.RealizedBy S h v w δ B ∧
      ∀ {A : Type} (color : C → A) (k : C → ℤ),
        ∃! J : FramedLink A, Presents b.toPolygon color k J :=
  ⟨b.isotopy,b.realized,fun color k => b.toPolygon.presentation color k⟩

theorem Mesh.links (m : Mesh F S h δ n) :
    ∃ (v w : C → Fin n → E3) (a : Approximation F S h δ v w) (B : AmbientIsotopy S3),
      F.RealizedBy S h v w δ B ∧
      ∀ {A : Type} (color : C → A) (k : C → ℤ), ∃! J : FramedLink A, Presents a.toPolygon color k J := by
  obtain ⟨v,a⟩ := m.sample
  exact ⟨v,_,a,a.toBand.links⟩

variable [DiscreteTopology C]

theorem chart_links (F : SphereFraming L) (S : Stereo) (h : L.Avoids S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∃ (v w : C → Fin n → E3) (a : Approximation F S h δ v w) (B : AmbientIsotopy S3),
        F.RealizedBy S h v w δ B ∧
        ∀ {A : Type} (color : C → A) (k : C → ℤ), ∃! J : FramedLink A, Presents a.toPolygon color k J := by
  obtain ⟨δ,hd,_,hp⟩ := chart_mesh F S h
  refine ⟨δ,hd,?_⟩
  filter_upwards [hp] with n hn inst
  exact hn.links

theorem sphere_links (F : SphereFraming L) :
    ∃ (S : Stereo) (h : L.Avoids S), S.Positive ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
        ∃ (v w : C → Fin n → E3) (a : Approximation F S h δ v w) (B : AmbientIsotopy S3),
          F.RealizedBy S h v w δ B ∧
          ∀ {A : Type} (color : C → A) (k : C → ℤ),
            ∃! J : FramedLink A, Presents a.toPolygon color k J := by
  obtain ⟨S,pos,h⟩ := L.exists_positive_chart
  exact ⟨S,h,pos,chart_links F S h⟩

end LeanK6.Divisibility.Spatial
end

