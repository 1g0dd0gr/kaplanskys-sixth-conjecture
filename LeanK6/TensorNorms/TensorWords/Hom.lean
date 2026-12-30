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

public import LeanK6.TensorNorms.SimpleObjects.Family
public import LeanK6.Divisibility.TensorProducts.FeeBase

/-! # Transport of Hom spaces, preserving composition and the trace form -/
@[expose] public section
noncomputable section

namespace LeanK6.AllWords
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Module
open LeanK6.Simple LeanK6.Ultra LeanK6.Orthogonal LeanK6.TraceBounds.External

variable {K ι : Type} [Field K] [Fintype ι] {t : Table ι} {x : Slot ι → K}
    {U V W X Y Z : Letter.{0} t x}
    (u : Iso U X) (v : Iso V Y) (w : Iso W Z)

def changeMap : Maps U V ≃ₗ[K] Maps X Y where
  toFun f := ⟨v.f * f.val * u.g, Maps.comp (Maps.comp v.hf f.property) u.hg⟩
  invFun f := ⟨v.g * f.val * u.f, Maps.comp (Maps.comp v.hg f.property) u.hf⟩
  map_add' f g := Subtype.ext (show v.f * (f.val + g.val) * u.g = _ by
    rw [Matrix.mul_add,Matrix.add_mul]; rfl)
  map_smul' c f := Subtype.ext (show v.f * (c • f.val) * u.g = _ by
    rw [Matrix.mul_smul,Matrix.smul_mul]; rfl)
  left_inv f := by
    apply Subtype.ext
    change v.g * (v.f * f.val * u.g) * u.f = f.val
    rw [Matrix.mul_assoc,Matrix.mul_assoc _ u.g,u.gf,Matrix.mul_one,← Matrix.mul_assoc,
      v.gf,Matrix.one_mul]
  right_inv g := by
    apply Subtype.ext
    change v.f * (v.g * g.val * u.f) * u.g = g.val
    rw [Matrix.mul_assoc,Matrix.mul_assoc _ u.f,u.fg,Matrix.mul_one,← Matrix.mul_assoc,
      v.fg,Matrix.one_mul]

theorem changeMap_comp (g : Maps V W) (f : Maps U V) :
    (changeMap v w g).val * (changeMap u v f).val =
      (changeMap u w ⟨g.val * f.val, Maps.comp g.property f.property⟩).val := by
  change w.f * g.val * v.g * (v.f * f.val * u.g) = w.f * (g.val * f.val) * u.g
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc v.g v.f,v.gf,Matrix.one_mul]

theorem trace_conjugate (f : Matrix X.V Y.V K) (g : Matrix Y.V X.V K) :
    Matrix.trace ((u.g * f * v.f) * (v.g * g * u.f)) = Matrix.trace (f * g) := by
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc v.f v.g,v.fg,Matrix.one_mul]
  rw [Matrix.trace_mul_comm,Matrix.mul_assoc,Matrix.mul_assoc,u.fg,Matrix.mul_one]

/-- Transport the trace-pairing bounds through the two isomorphisms. -/
theorem change_gap {s : Maps X Y → WithTop ℝ} {r : Maps Y X → WithTop ℝ}
    {a : AddValuation K (WithTop ℝ)} {C : WithTop ℝ}
    (B : ScalarBalls a) (full : Function.Surjective a) (h : IsNorm a s)
    (gap : ∀ e : Maps Y X ≃ₗ[K] Dual K (Maps X Y),
      (∀ f g, e f g = Matrix.trace (f.val * g.val)) → PairingGap a s r e C)
    (e : Maps V U ≃ₗ[K] Dual K (Maps U V))
    (he : ∀ f g, e f g = Matrix.trace (f.val * g.val)) :
    PairingGap a (s ∘ changeMap u v) (r ∘ changeMap v u) e C := by
  refine transport_gap h B full (changeMap u v).symm (changeMap v u).symm e (gap _ ?_)
  intro f g
  change e ((changeMap v u).symm f) ((changeMap u v).symm g) = _
  rw [he]
  exact trace_conjugate u v f.val g.val

end LeanK6.AllWords
