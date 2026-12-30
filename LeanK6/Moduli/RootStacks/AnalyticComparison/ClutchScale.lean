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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchCones
public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchSew
public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleLifts
public import LeanK6.Moduli.RootStacks.Equations.TransportSheaf

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

open Algebraic RootAlgebra

namespace Clutching
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open Framed Bundled

theorem jump_scale {x y : Local m r S} (e : embed x = embed y) (k : Moduli.Index m) :
    scale (frameHom x y (jump e)) k = 1 := by
  rcases subsingleton_or_nontrivial S.unop with h|h
  · exact Units.ext (Subsingleton.elim _ _)
  obtain rfl := embed_injective e
  rw [jump_id,frameHom_id]
  rfl

theorem change_scale (x : (Bundle.objects m r).Pt S.unop) (f : T ⟶ S)
    (h : Domain x f) (g : U ⟶ T) (k : Moduli.Index m) :
    scale (frameHom _ _ ((lift x).change f h g)) k = 1 :=
  jump_scale (chart_change x f h g) k

open LeanK6.PeriodMaps.Spheres
variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
  (J : Join t s n a)

theorem collar (x : (Bundle.objects t r).Pt S.unop) (y : (Bundle.objects s r).Pt S.unop)
    (f : T ⟶ S) (hx : Domain x f) (hy : Domain y f) (g : U ⟶ T) (k : Moduli.Index n) :
    scale ((rule J r).change (lift x) (lift y) f hx hy g) k = 1 := by
  rw [Rule.change,Rule.via,scale_comp,scale_eqToHom,one_mul]
  change (Sew.line J k).role.eval
    (scale (frameHom _ _ ((lift x).change f hx g)))
    (scale (frameHom _ _ ((lift y).change f hy g))) = 1
  rw [funext (change_scale x f hx g),funext (change_scale y f hy g)]
  exact (Sew.line J k).role.one

variable {x : (Bundle.objects t r).Pt S.unop} {y : (Bundle.objects s r).Pt S.unop}
    {z : (Bundle.objects n r).Pt S.unop}

abbrev Match (x : (Bundle.objects t r).Pt S.unop) (y : (Bundle.objects s r).Pt S.unop)
    (z : (Bundle.objects n r).Pt S.unop) :=
  (lift (S:=S) z).Hom ((rule J r).output (lift x) (lift y))

abbrev Common (x : (Bundle.objects t r).Pt S.unop) (y : (Bundle.objects s r).Pt S.unop)
    (z : (Bundle.objects n r).Pt S.unop) : Sieve S :=
  Domain z ⊓ (rule J r).domain (lift x) (lift y)

theorem common_cover : Common (S:=S) J x y z ∈ etaleTopology S :=
  etaleTopology.intersection_covering (lift (S:=S) z).cover
    ((rule J r).covers (lift x) (lift y))

def factor (p : Match (S:=S) J x y z) (k : Moduli.Index n) (f : T ⟶ S) (h : Common J x y z f) :
    T.unopˣ :=
  scale ((rule J r).frameArrow p f h.1 h.2) k

theorem factor_res (p : Match (S:=S) J x y z) (k : Moduli.Index n)
    (f : T ⟶ S) (h : Common J x y z f) (g : U ⟶ T) :
    Units.map g.unop.hom.toMonoidHom (factor J p k f h) =
      factor J p k (g ≫ f) ((Common J x y z).downward_closed h g) := by
  have e := congrArg (fun a => scale a k) ((rule J r).frameArrow_res p f h.1 h.2 g)
  simp only [scale_comp,scale_push,reset,scale_eqToHom,one_mul] at e
  erw [collar J x y,change_scale z,mul_one,one_mul] at e
  exact e

theorem global_factor (p : Match (S:=S) J x y z) (k : Moduli.Index n) :
    ∃ w : S.unopˣ, ∀ {T : Site} (f : T ⟶ S) (h : Common J x y z f),
      Units.map f.unop.hom.toMonoidHom w = factor J p k f h :=
  Frame.Transport.glue_unit (common_cover J) (factor J p k) (factor_res J p k)

end Clutching

end LeanK6.Divisibility.RootComparison.Etale
end
