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

public import LeanK6.Moduli.Stacks.Orbifolds.Family
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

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

def HasValue {V : Type} [AddCommGroup V] [Module ℂ V] (f : ℝ → V) (v : V) : Prop :=
  ∀ ℓ : Module.Dual ℂ V, HasDerivAt (fun t => ℓ (f t)) (ℓ v) 0

namespace HasValue

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {f : ℝ → V} {v : V}

theorem unique {w : V} (hv : HasValue f v) (hw : HasValue f w) : v = w := by
  apply sub_eq_zero.mp
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp (fun ℓ => ?_)
  rw [map_sub,(hv ℓ).unique (hw ℓ),sub_self]

theorem map (hv : HasValue f v) (P : V →ₗ[ℂ] W) {g : ℝ → W} (e : ∀ t, g t = P (f t)) :
    HasValue g (P v) := by
  intro ℓ
  simp_rw [e]
  exact hv (ℓ.comp P)

end HasValue

namespace Atlas

variable {A D B : Atlas} {Y : Type u} [Groupoid.{v} Y]

def radial (r : C(ℝ,A.Obj)) (t : ℝ) : Path (r 0) (r t) where
  toFun u := r (u.val * t)
  continuous_toFun := r.continuous.comp (continuous_subtypeVal.mul continuous_const)
  source' := by simp
  target' := by simp

def primitive (E : LocalSystem Y) (b : E.Z) (f : A.Orb ⥤ Y) (r : C(ℝ,A.Obj)) (t : ℝ) :
    E.fiber (f.obj (A.vertex (r 0))) :=
  b.val _ _ (f.map (A.segment ⟦radial (A := A) r t⟧))

theorem derivative {a : Representatives A.Orb} {b : Representatives Y}
    {f g : A.Orb ⥤ Y} (α : f ⟶ g) (hf : a.Admissible b f) (hg : a.Admissible b g)
    (E : LocalSystem Y) (ss : E.Semisimple) (c : E.H) (r : C(ℝ,A.Obj))
    {v : E.fiber (f.obj (A.vertex (r 0)))}
    (hv : HasValue (primitive E (b.lift E ss c) f r) v) :
    HasValue (primitive E (b.lift E ss c) g r) (E.parallel (α.app (A.vertex (r 0))) v) :=
  hv.map (E.parallel (α.app (A.vertex (r 0)))).toLinearMap (fun t =>
    Representatives.along hf hg E ss c α (A.segment ⟦radial (A := A) r t⟧))

namespace Family

variable (F : Family A D B) (E : LocalSystem B.Orb) (ss : E.Semisimple) (c : E.H)
  {a : Representatives A.Orb} {b : Representatives B.Orb}

theorem tangent_lemma_4_1 {d d' : D.Orb} (γ : d ⟶ d')
    (hf : a.Admissible b (F.horizontal d)) (hg : a.Admissible b (F.horizontal d'))
    (r : C(ℝ,A.Obj)) {v : E.fiber ((F.horizontal d).obj (A.vertex (r 0)))}
    {w : E.fiber ((F.horizontal d').obj (A.vertex (r 0)))}
    (hv : HasValue (primitive E (b.lift E ss c) (F.horizontal d) r) v)
    (hw : HasValue (primitive E (b.lift E ss c) (F.horizontal d') r) w) :
    w = E.parallel ((F.vertical (A.vertex (r 0))).map γ) v :=
  hw.unique (derivative (F.tracks γ) hf hg E ss c r hv)

theorem automorphism {d : D.Obj} (α : d ⟶ d)
    (hf : a.Admissible b (F.horizontal (D.vertex d))) (r : C(ℝ,A.Obj))
    {v : E.fiber ((F.horizontal (D.vertex d)).obj (A.vertex (r 0)))}
    (hv : HasValue (primitive E (b.lift E ss c) (F.horizontal (D.vertex d)) r) v) :
    E.parallel ((F.vertical (A.vertex (r 0))).map (D.inertia d α)) v = v :=
  (F.tangent_lemma_4_1 E ss c (D.inertia d α) hf hf r hv hv).symm

end Family

end Atlas

end LeanK6.Divisibility.Orbifold
end
