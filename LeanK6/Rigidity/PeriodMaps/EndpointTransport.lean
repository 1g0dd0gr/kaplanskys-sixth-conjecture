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

public import LeanK6.Rigidity.PeriodMaps.Endpoint
public import LeanK6.ColoredSpheres.RelativeHomology.FamilyForm

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 960000
set_option synthInstance.maxSize 5800
set_option synthInstance.maxHeartbeats 150000

/-! Endpoint comparison under the uncut identification of invariant
spaces. The same affine correction identifies all the loop readings. -/
noncomputable section
namespace LeanK6.PeriodMaps.Canonical
open Module LinearMap Atlas Unpack
open scoped unitInterval

variable {k X E G H : Type} [Field k] [AddCommGroup X] [Module k X]
  [AddCommGroup E] [Module k E] [Group G] [Group H]
  (q : Period k G (Dual k X)) (p : Period k H (Dual k E))
  («σ» : H →* Module.End k E)

structure Uncut where
  f : H →* G
  onto : Function.Surjective f
  a : X ≃ₗ[k] E
  ρ : G →* Module.End k X
  dual : q.T = Adjoint.dualAction ρ
  flat : ∀ g x, a (ρ (f g) x) = «σ» g (a x)
  offset : Dual k X
  prism : ∀ g, q.b (f g) = (p.b g).comp a.toLinearMap + (offset - q.T (f g) offset)

variable {q p «σ»}

variable (ψ : I → Dual k E)

def Uncut.form (s : Uncut q p «σ») : Form I (Dual k X) I :=
  LeanK6.PeriodMaps.Family.ofPrimitive (fun t => (ψ t).comp s.a.toLinearMap)

theorem Uncut.read (s : Uncut q p «σ») {i j : I} (l : Path i j) (x : X) :
    Form.read (s.form ψ) l x =
      Form.read (LeanK6.PeriodMaps.Family.ofPrimitive ψ) l (s.a x) := by
  rw [Uncut.form, LeanK6.PeriodMaps.Family.ofPrimitive_read,
    LeanK6.PeriodMaps.Family.ofPrimitive_read]
  rfl

theorem Uncut.inertia (s : Uncut q p «σ») (γ : Bool → H) (δ : Bool → G)
    (he : ∀ b, δ b = s.f (γ b))
    (o : Dual k E) (ho : Inertia p «σ» γ (LeanK6.PeriodMaps.Family.ofPrimitive ψ) o) :
    Inertia q s.ρ δ (s.form ψ) (o.comp s.a.toLinearMap + s.offset) := by
  let F := LeanK6.PeriodMaps.Family.ofPrimitive ψ
  intro b z x
  have hp (y : E) :
      p.b (γ b) y = (Form.read F (toward b) y + o y) -
        (Form.read F (toward b) («σ» ((γ b)⁻¹) y) + o («σ» ((γ b)⁻¹) y)) :=
    add_right_cancel ((ho b 0 y).symm.trans (around_apply «σ» γ F o b 0 y))
  have hf : s.a (s.ρ ((δ b)⁻¹) x) = «σ» ((γ b)⁻¹) (s.a x) := by
    rw [he, ← map_inv, s.flat]
  have hb : q.b (δ b) x = p.b (γ b) (s.a x) +
      (s.offset x - s.offset (s.ρ ((δ b)⁻¹) x)) := by
    rw [he, s.prism, s.dual]
    rfl
  rw [around_apply]
  apply congrArg (· + z (s.ρ ((δ b)⁻¹) x))
  change Form.read (s.form ψ) (toward b) x + (o (s.a x) + s.offset x) -
    (Form.read (s.form ψ) (toward b) (s.ρ ((δ b)⁻¹) x) +
      (o (s.a (s.ρ ((δ b)⁻¹) x)) + s.offset (s.ρ ((δ b)⁻¹) x))) = q.b (δ b) x
  rw [hb, hp, s.read, s.read, hf]
  dsimp only [F]
  abel

theorem Uncut.origin (s : Uncut q p «σ») (hp : p.T = Adjoint.dualAction «σ»)
    (g : H) (o : Dual k E) (ho : p.b g = o - p.T g o) :
    q.b (s.f g) = (o.comp s.a.toLinearMap + s.offset) -
      q.T (s.f g) (o.comp s.a.toLinearMap + s.offset) := by
  rw [s.prism, ho, map_add]
  have he : (p.T g o).comp s.a.toLinearMap = q.T (s.f g) (o.comp s.a.toLinearMap) := by
    rw [s.dual, hp]
    apply LinearMap.ext
    intro x
    change o («σ» g⁻¹ (s.a x)) = o (s.a (s.ρ ((s.f g)⁻¹) x))
    rw [← map_inv, s.flat]
  rw [sub_comp, he]
  abel

end LeanK6.PeriodMaps.Canonical
