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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.Local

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

variable {n l : ℕ} {d : Data m S.unop} {e : Data n S.unop} {c : Data l S.unop}

structure Relative {S : Site} (d : Data m S.unop) (e : Data n S.unop) where
  eval : ∀ {T : Site} (f : T ⟶ S), Data.Curve (imageOf d f) → Data.Curve (imageOf e f)
  natural : ∀ {T U : Site} (f : T ⟶ S) (g : U ⟶ T) (p : Data.Curve (imageOf d f)),
    Data.Moving.baseChange (imageOf e f) g.unop.hom.toRingHom (eval f p) =
      eval (g ≫ f) (Data.Moving.baseChange (imageOf d f) g.unop.hom.toRingHom p)

namespace Relative
variable (F : Relative (S:=S) d e)

def compose (G : Relative (S:=S) e c) : Relative (S:=S) d c where
  eval f p := G.eval f (F.eval f p)
  natural f g p := by rw [G.natural,F.natural]

def pull (f : T ⟶ S) : Relative (S:=T) (imageOf d f) (imageOf e f) where
  eval g := F.eval (g ≫ f)
  natural g k p := F.natural (g ≫ f) k p

def localMap (u : AffineFiber (S:=S) d) : Local e (available u) where
  app f hf := F.eval f (present u f hf)
  change f hf g := by rw [F.natural,present_change]

def map (u : AffineFiber (S:=S) d) : AffineFiber (S:=S) e :=
  (F.localMap u).descend (available_cover u)

theorem map_local {u : AffineFiber (S:=S) d} {f : T ⟶ S} {p : Data.Curve (imageOf d f)}
    (h : transport f u = embed (S:=T) (imageOf d f) p) :
    transport f (F.map u) = embed (S:=T) (imageOf e f) (F.eval f p) := by
  have hf : available u f := ⟨p,h⟩
  have a := (embed (S:=T) _).injective ((display u f hf).symm.trans h)
  rw [map,Local.restrict_descend _ _ _ hf]
  exact congrArg (fun z => embed (S:=T) (imageOf e f) (F.eval f z)) a

theorem map_embed (p : Data.Curve d) :
    F.map (embed (S:=S) d p) = embed (S:=S) e (F.eval (𝟙 S) p) :=
  (transport_id _).symm.trans (F.map_local (f:=𝟙 S) (p:=p) (transport_id _))

theorem map_compose (G : Relative (S:=S) e c) (u : AffineFiber (S:=S) d) :
    (F.compose G).map u = G.map (F.map u) := by
  apply unique (available_cover u)
  intro T f h
  exact ((F.compose G).map_local (display u f h)).trans
    (G.map_local (F.map_local (display u f h))).symm

theorem map_pull (f : T ⟶ S) (u : AffineFiber (S:=S) d) :
    transport f (F.map u) = (F.pull f).map (transport f u) := by
  apply unique (etaleTopology.pullback_stable f (available_cover u))
  intro U g h
  rw [transport_comp,F.map_local (display u (g ≫ f) h)]
  exact ((F.pull f).map_local (f:=g) (p:=present u _ h)
    ((transport_comp f g _).trans (display u _ h))).symm

theorem injective (i : ∀ {T : Site} (f : T ⟶ S), Function.Injective (F.eval f)) :
    Function.Injective F.map := by
  intro p q e
  apply unique (etaleTopology.intersection_covering (available_cover p) (available_cover q))
  intro T f h
  have u := F.map_local (display p f h.1)
  have v := F.map_local (display q f h.2)
  rw [e] at u
  rw [display p f h.1,display q f h.2,i f ((embed (S:=T) _).injective (u.symm.trans v))]

theorem unique_map (G : AffineFiber (S:=S) d → AffineFiber (S:=S) e)
    (h : ∀ {T : Site} (u : AffineFiber (S:=S) d) (f : T ⟶ S) (p : Data.Curve (imageOf d f)),
      transport f u = embed (S:=T) (imageOf d f) p →
      transport f (G u) = embed (S:=T) (imageOf e f) (F.eval f p)) : G = F.map := by
  funext u
  apply unique (available_cover u)
  intro T f l
  exact (h _ _ _ (display u f l)).trans (F.map_local (display u f l)).symm

end Relative

end Universal

end LeanK6.Divisibility.RootAlgebra.Ratios
end
