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

public import LeanK6.TensorNorms.FiniteSubsets.Words
public import LeanK6.TensorNorms.SimpleObjects.Trace
public import LeanK6.TensorNorms.SimpleObjects.References
public import LeanK6.TensorNorms.FiniteSubsets.Basis

/-! # The Hom-spaces of the countable family and their structural maps -/
@[expose] public section
noncomputable section
namespace LeanK6.Exhaust
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.Ribbon LeanK6.Simple Module Matrix
open scoped Kronecker

attribute [local implicit_reducible] Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} {hb : Fits b t}

def compose (U V W : Letter.{0} t (read b)) :
    Maps V W →ₗ[K] Maps U V →ₗ[K] Maps U W :=
  LinearMap.mk₂ K (fun g f => ⟨g.val * f.val,Maps.comp g.property f.property⟩)
    (by intros; apply Subtype.ext; exact Matrix.add_mul _ _ _)
    (by intros; apply Subtype.ext; exact Matrix.smul_mul _ _ _)
    (by intros; apply Subtype.ext; exact Matrix.mul_add _ _ _)
    (by intros; apply Subtype.ext; exact Matrix.mul_smul _ _ _)

def tensorMap (hb : Fits b t) (U V W Z : Letter.{0} t (read b)) :
    Maps U V →ₗ[K] Maps W Z →ₗ[K] Maps (tensor b hb U W) (tensor b hb V Z) :=
  LinearMap.mk₂ K (fun f g => ⟨f.val ⊗ₖ g.val,Maps.tensor b hb f.property g.property⟩)
    (by intros; apply Subtype.ext; exact Matrix.add_kronecker _ _ _)
    (by intros; apply Subtype.ext; exact Matrix.smul_kronecker _ _ _)
    (by intros; apply Subtype.ext; exact Matrix.kronecker_add _ _ _)
    (by intros; apply Subtype.ext; exact Matrix.kronecker_smul _ _ _)

end
end LeanK6.Exhaust

namespace LeanK6.Simple.Data
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.Ribbon LeanK6.Exhaust Module Matrix Filter
open LeanK6.IntegralTensors.Orbit

variable {p : ℕ} [Fact p.Prime] {H ι S : Type} [Ring H] [HopfAlgebra (PadicAlgCl p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (PadicAlgCl p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H))}
    [Fintype S] [DecidableEq S] (T : Data b hb hs S)

abbrev X (w : W S) := W.obj hs T.L hb w
abbrev frame (w : W S) := W.form hs T.L hb w
abbrev hom (u v : W S) := ↥(Maps (T.X u) (T.X v))
abbrev size (u v : W S) := finrank (PadicAlgCl p) (T.hom u v)
abbrev Idx (u v : W S) := Fin (T.size u v)

def standard (u v : W S) : Basis (T.Idx u v) (PadicAlgCl p) (T.hom u v) :=
  Module.finBasis _ _

def colors (i : W S × W S) : Color b hb :=
  color (T.frame i.1) (T.frame i.2) (T.standard i.1 i.2)

abbrev Stage := Env T.colors

def basis (g : T.Stage) (u v : W S) : Basis (T.Idx u v) (PadicAlgCl p) (T.hom u v) :=
  changed (T.standard u v) (g (u,v))

def traceIso (u v : W S) :
    T.hom v u ≃ₗ[PadicAlgCl p] Dual (PadicAlgCl p) (T.hom u v) :=
  (Classical.choice (T.family.split (T.X u))).perfect
    (Classical.choice (T.family.split (T.X v))) T.family

theorem traceIso_apply (u v : W S) (g : T.hom v u) (f : T.hom u v) :
    T.traceIso u v g f = trace (g.val * f.val) := rfl

def integral (g : T.Stage) (u v : W S) (f : Matrix (T.X v).V (T.X u).V (PadicAlgCl p)) : Prop :=
  ∃ h : f ∈ Maps (T.X u) (T.X v), ∀ i, (T.basis g u v).repr ⟨f,h⟩ i ∈ integers p

def supported (G : ℕ → T.Stage) (u v : W S)
    (f : Matrix (T.X v).V (T.X u).V (PadicAlgCl p)) : Prop :=
  ∀ᶠ n in atTop, T.integral (G n) u v f

end LeanK6.Simple.Data
