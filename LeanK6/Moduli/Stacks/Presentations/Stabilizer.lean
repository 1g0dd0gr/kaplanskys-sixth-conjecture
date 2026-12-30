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

public import LeanK6.Moduli.Stacks.Presentations.Proper

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Presentation
open CategoryTheory Topology Set Filter Metric
open scoped ContDiff Classical

variable (X : Presentation)

structure Stab (p : X.U.C) where
  val : X.R.C
  left : X.s.map val = p
  right : X.t.map val = p

namespace Stab

variable {X} {p : X.U.C}

@[ext] theorem ext {a b : X.Stab p} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  congr

instance : Finite (X.Stab p) :=
  letI := (X.finite_fiber p p).to_subtype
  Finite.of_injective (fun a : X.Stab p => (⟨a.val,a.left,a.right⟩ :
    {r : X.R.C // X.s.map r = p ∧ X.t.map r = p}))
    fun _ _ h => ext (congrArg Subtype.val h)

instance : Group (X.Stab p) where
  one := ⟨X.identity p,X.rule.se _,X.rule.te _⟩
  mul a b := ⟨X.transport a.val b.val (a.right.trans b.left.symm),
    (X.start _ _ _).trans a.left,(X.stop _ _ _).trans b.right⟩
  one_mul a := ext (X.id_left a.val p a.left)
  mul_one a := ext (X.id_right a.val p a.right)
  mul_assoc a b c := ext (X.rule.assoc a.val b.val c.val (a.right.trans b.left.symm)
    (b.right.trans c.left.symm))
  inv a := ⟨X.reverse a.val,(X.rule.si _).trans a.right,(X.rule.ti _).trans a.left⟩
  inv_mul_cancel a := ext ((X.rule.left_inv a.val).trans (congrArg X.identity a.right))

theorem val_one : (1 : X.Stab p).val = X.identity p := rfl

theorem val_mul (a b : X.Stab p) :
    (a*b).val = X.transport a.val b.val (a.right.trans b.left.symm) := rfl

end Stab

def multiply (a b : X.R.C) : X.R.C :=
  if h : X.t.map a = X.s.map b then X.transport a b h else a

theorem multiply_of (a b : X.R.C) (h : X.t.map a = X.s.map b) :
    X.multiply a b = X.transport a b h := by simp only [multiply,h,↓reduceDIte]

theorem tendsto_multiply {T : Type} {l : Filter T} {f g : T → X.R.C} {a b : X.R.C}
    (h : X.t.map a = X.s.map b)
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
    (u : ∀ᶠ i in l, X.t.map (f i) = X.s.map (g i)) :
    Tendsto (fun i => X.multiply (f i) (g i)) l (𝓝 (X.transport a b h)) := by
  have e : Tendsto (fun i => Sum.elim (f i).val (g i).val) l (𝓝 (Sum.elim a.val b.val)) := by
    refine tendsto_pi_nhds.mpr ?_
    rintro (i | i)
    · exact (tendsto_subtype_rng.mp hf).apply_nhds i
    · exact (tendsto_subtype_rng.mp hg).apply_nhds i
  rw [tendsto_subtype_rng,tendsto_pi_nhds]
  intro i
  have hp := (PolynomialData.smooth (X.product i) (d:=∞)).continuous
  refine ((hp.tendsto _).comp e).congr' ?_
  filter_upwards [u] with j hj
  simp only [Function.comp_apply,X.multiply_of _ _ hj]
  rfl

end LeanK6.Divisibility.Algebraic.Presentation
end
