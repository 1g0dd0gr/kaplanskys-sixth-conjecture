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

public import LeanK6.Moduli.Stacks.Orbifolds.Refinement

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps

namespace LeanK6.Divisibility.Orbifold

universe u v w z

open scoped unitInterval

namespace Atlas.Refinement

variable {A B : Atlas} (R : Refinement A B) {x y z : B.Obj}

abbrev last (p : Path.Homotopic.Quotient x y) (a : R.Fiber x) : R.Fiber y :=
  R.covering.monodromy p a

def rise (p : Path.Homotopic.Quotient x y) (a : R.Fiber x) :
    A.vertex a.val ⟶ A.vertex (R.last p a).val :=
  A.segment (R.covering.liftPathQuotient p a)

def step (p : Path.Homotopic.Quotient x y) (a : R.Fiber x) (b : R.Fiber y) :
    A.vertex a.val ⟶ A.vertex b.val :=
  R.rise p a ≫ R.shift (𝟙 y) (R.last p a) b

theorem step_via (p : Path.Homotopic.Quotient x y) (a : R.Fiber x) (b c : R.Fiber y)
    (q : Path.Homotopic.Quotient a.val c.val)
    (h : q.map R.proj.onPoints = p.cast (R.above a) (R.above c)) :
    R.step p a b = A.segment q ≫ R.shift (𝟙 y) c b := by
  have hc : R.last p a = c :=
    R.covering.monodromy_eq_of_map_eq (γ := p) (ex := a) (ey := c) q h
  subst c
  have e : R.covering.liftPathQuotient p a = q :=
    R.injective_segment ((R.covering.map_liftPathQuotient p a).trans h.symm)
  rw [step,rise,e]

theorem step_refl (a b : R.Fiber x) : R.step (.refl x) a b = R.shift (𝟙 x) a b := by
  have refl_cast {x y : B.Obj} (e : y = x) :
      (Path.Homotopic.Quotient.refl x).cast e e = .refl y := by subst y; rfl
  rw [R.step_via (.refl x) a b a (.refl a.val) (refl_cast (R.above a)).symm,
    A.segment_refl,Category.id_comp]

theorem step_image {u v : A.Obj} (p : Path.Homotopic.Quotient u v) (b : R.Fiber (R.proj.base.obj v)) :
    R.step (p.map R.proj.onPoints) (R.over u) b =
    A.segment p ≫ R.shift (𝟙 _) (R.over v) b :=
  R.step_via (p.map R.proj.onPoints) (R.over u) b (R.over v) p (Path.Homotopic.Quotient.cast_rfl_rfl _).symm

theorem step_concat (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z)
    (a : R.Fiber x) (c : R.Fiber z) :
    R.step (p.trans q) a c = R.rise p a ≫ R.step q (R.last p a) c := by
  let o := R.last p a
  let e := R.last q o
  let r := R.covering.liftPathQuotient p a
  let s := R.covering.liftPathQuotient q o
  have casts {x' y' z' : B.Obj} (hx : x' = x) (hy : y' = y) (hz : z' = z) :
      (p.cast hx hy).trans (q.cast hy hz) = (p.trans q).cast hx hz := by
    subst x' y' z'
    simp
  have proj : (r.trans s).map R.proj.onPoints = (p.trans q).cast (R.above a) (R.above e) := by
    have h : (r.trans s).map R.proj.onPoints =
        (r.map R.proj.onPoints).trans (s.map R.proj.onPoints) :=
      (FundamentalGroupoid.map R.proj.onPoints).map_comp
        (FundamentalGroupoid.fromPath r) (FundamentalGroupoid.fromPath s)
    rw [h,show r.map R.proj.onPoints = p.cast (R.above a) (R.above o) from
      R.covering.map_liftPathQuotient p a,show s.map R.proj.onPoints = q.cast (R.above o) (R.above e)
      from R.covering.map_liftPathQuotient q o,casts]
  rw [R.step_via _ _ _ e (r.trans s) proj,A.segment_trans,Category.assoc]
  rfl

def track (p : Path x y) (a : R.Fiber x) : Path a.val (R.last ⟦p⟧ a).val where
  toContinuousMap := R.covering.liftPath p.toContinuousMap a.val (p.source.trans (R.above a).symm)
  source' := R.covering.liftPath_zero _ _ _
  target' := (R.covering.coe_monodromy_mk p a).symm

theorem track_proj (p : Path x y) (a : R.Fiber x) (t : I) :
    R.proj.base.obj (R.track p a t) = p t :=
  congrFun (R.covering.liftPath_lifts p.toContinuousMap a.val
    (p.source.trans (R.above a).symm)) t

theorem rise_track (p : Path x y) (a : R.Fiber x) : R.rise ⟦p⟧ a = A.segment ⟦R.track p a⟧ := by
  apply congrArg A.segment
  apply R.injective_segment
  have h : (R.track p a).map R.proj.objects =
      p.cast (R.above a) (R.above (R.last ⟦p⟧ a)) :=
    Path.ext (funext (R.track_proj p a))
  exact (R.covering.map_liftPathQuotient ⟦p⟧ a).trans
    (congrArg Path.Homotopic.Quotient.mk h.symm)

variable {g h : Arrow B.Obj} (p : Path g h) (a : R.Fiber g.src) (b : R.Fiber g.tgt)

def across (t : I) : Arrow A.Obj :=
  R.liftTransition (p t) ⟨R.track (p.map B.source) a t,R.track_proj (p.map B.source) a t⟩
    ⟨R.track (p.map B.target) b t,R.track_proj (p.map B.target) b t⟩

theorem across_proj (t : I) : R.proj.onArrow (R.across p a b t) = p t :=
  R.transition_proj _ _ _

def liftSquare : Path (R.liftTransition g a b)
    (R.liftTransition h (R.last ⟦p.map B.source⟧ a) (R.last ⟦p.map B.target⟧ b)) where
  toFun := R.across p a b
  continuous_toFun := R.continuous_family _ (R.track (p.map B.source) a).continuous
    (R.track (p.map B.target) b).continuous (by rw [funext (R.across_proj p a b)]; exact p.continuous)
  source' := R.arrow_injective (R.track (p.map B.source) a).source (R.track (p.map B.target) b).source
    ((R.across_proj p a b 0).trans (p.source.trans (R.transition_proj _ _ _).symm))
  target' := R.arrow_injective (R.track (p.map B.source) a).target (R.track (p.map B.target) b).target
    ((R.across_proj p a b 1).trans (p.target.trans (R.transition_proj _ _ _).symm))

theorem rise_square :
    R.rise ⟦p.map B.source⟧ a ≫ R.shift h.hom (R.last ⟦p.map B.source⟧ a) (R.last ⟦p.map B.target⟧ b) =
    R.shift g.hom a b ≫ R.rise ⟦p.map B.target⟧ b := by
  rw [R.rise_track,R.rise_track]
  exact A.square (R.liftSquare p a b)

theorem step_square (c : R.Fiber h.src) (d : R.Fiber h.tgt) :
    R.step ⟦p.map B.source⟧ a c ≫ R.shift h.hom c d =
    R.shift g.hom a b ≫ R.step ⟦p.map B.target⟧ b d := by
  rw [step,step,Category.assoc,R.shift_comp,Category.id_comp,
    ← Category.assoc,← R.rise_square p,Category.assoc,R.shift_comp,Category.comp_id]

theorem step_base (q : Path.Homotopic.Quotient x y) (a b : R.Fiber x) (c : R.Fiber y) :
    R.shift (𝟙 x) a b ≫ R.step q b c = R.step q a c := by
  obtain ⟨q,rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  have e := R.step_square (q.map B.unit) a b c c
  change R.step ⟦q⟧ a c ≫ R.shift (𝟙 y) c c = R.shift (𝟙 x) a b ≫ R.step ⟦q⟧ b c at e
  rw [R.shift_id,Category.comp_id] at e
  exact e.symm

theorem step_trans (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z)
    (a : R.Fiber x) (b : R.Fiber y) (c : R.Fiber z) :
    R.step (p.trans q) a c = R.step p a b ≫ R.step q b c := by
  rw [R.step_concat]
  conv_rhs => lhs; unfold step
  rw [Category.assoc,R.step_base]

end Atlas.Refinement

end LeanK6.Divisibility.Orbifold
end
