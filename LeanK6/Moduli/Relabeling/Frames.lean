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

public import LeanK6.Moduli.Relabeling.Weight
public import LeanK6.Moduli.Relabeling.Lift

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open LeanK6.Divisibility Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open scoped Classical CategoryTheory.Prod
open Moduli
variable {S T U V : Site}
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra ℂ R] [Algebra ℂ R']
  {A B : Moduli.Tree m} (σ : Equiv.Perm (Fin m))

def reframe (x : Frame A r R) : Frame (tree σ A) r R where
  base := coarse σ x.base
  coeff k := (weight σ x.base (idx σ.symm k))⁻¹ * x.coeff (idx σ.symm k)
  sectionVal k := x.sectionVal (idx σ.symm k)
  power k := by
    obtain ⟨i,rfl⟩ := (idx σ).surjective k
    rw [idx_symm,Units.val_mul,mul_assoc,x.power,← weight_section σ x.base i,
      ← mul_assoc,Units.inv_mul,one_mul]
  mark i := x.mark (mark σ.symm i)

omit [NeZero r] in
theorem reframe_coeff (x : Frame A r R) (k : Index m) :
    (reframe σ x).coeff (idx σ k) = (weight σ x.base k)⁻¹ * x.coeff k := by
  simp only [reframe, idx_symm]

omit [NeZero r] in
theorem reframe_section (x : Frame A r R) (k : Index m) :
    (reframe σ x).sectionVal (idx σ k) = x.sectionVal k := by
  simp only [reframe, idx_symm]

omit [NeZero r] in
theorem reframe_push (x : Frame A r R) (f : R →+* R') :
    (reframe σ x).push f = reframe σ (x.push f) := by
  refine Frame.ext (coarse_push σ x.base f).symm ?_ rfl
  funext k
  obtain ⟨i,rfl⟩ := (idx σ).surjective k
  change Units.map f.toMonoidHom ((reframe σ x).coeff (idx σ i)) = _
  rw [reframe_coeff,reframe_coeff,map_mul,map_inv,weight_push]
  rfl

omit [NeZero r] in
theorem linear {x : Frame A r R} {y : Frame B r R} (a : Frame.Transport x y) (k : Index m) :
    (reframe σ x).coeff (idx σ k) * a.scale k ^ r =
      (common σ a.base).weight Fact.out (idx σ k) * (reframe σ y).coeff (idx σ k) := by
  rw [reframe_coeff,reframe_coeff,mul_assoc,a.linear]
  apply mul_left_cancel (a:=weight σ x.base k)
  rw [mul_inv_cancel_left,← mul_assoc,weight_common,mul_assoc,mul_inv_cancel_left]

def arrows {x : Frame A r R} {y : Frame B r R} (u : Frame.Transport x y) :
    Frame.Transport (reframe σ x) (reframe σ y) where
  base := common σ u.base
  scale k := u.scale (idx σ.symm k)
  linear k := by
    obtain ⟨i,rfl⟩ := (idx σ).surjective k
    rw [idx_symm]
    exact linear σ u i
  sections k := u.sections _

end LeanK6.Divisibility.RootAlgebra.LabelAction
end
