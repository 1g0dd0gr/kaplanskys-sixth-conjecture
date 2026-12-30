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

public import LeanK6.Divisibility.ProductActions.ExteriorTags
public import LeanK6.Divisibility.ProductActions.RDPad
public import LeanK6.Divisibility.DiagonalObject.Bend

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.TraceBounds.Center LeanK6.Ultra
open scoped Kronecker
set_option maxHeartbeats 600000
set_option maxRecDepth 5500

variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra (Local p) H] {b : Basis ι (Local p) H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {N : ℕ} {Q : Central b hb N}
local notation "K" => Local p

theorem support_comp {A B C : Letter.{0} t (read b)}
    {a : Form b hb A} {d : Form b hb B} {c : Form b hb C}
    {F : Matrix B.V A.V K} {G : Matrix C.V B.V K}
    (hF : Q.Support a d F) (hG : Q.Support d c G) :
    Q.Support a c (G*F) := by
  obtain ⟨f,hf⟩ := hF; obtain ⟨g,hg⟩ := hG
  exact ⟨Maps.comp g f,(add_nonneg hg hf).trans (Q.comp a d c ⟨G,g⟩ ⟨F,f⟩)⟩

theorem support_tensor {A B C D : Letter.{0} t (read b)}
    {a : Form b hb A} {d : Form b hb B} {c : Form b hb C} {z : Form b hb D}
    {F : Matrix B.V A.V K} {G : Matrix D.V C.V K}
    (hF : Q.Support a d F) (hG : Q.Support c z G) :
    Q.Support (a.tensor c) (d.tensor z) (F ⊗ₖ G) := by
  obtain ⟨f,hf⟩ := hF; obtain ⟨g,hg⟩ := hG
  exact ⟨Maps.tensor b hb f g,(add_nonneg hf hg).trans (Q.tensor a d c z ⟨F,f⟩ ⟨G,g⟩)⟩

theorem perm_chain {K' : Type} [Field K'] {A B C : Type} [Fintype B] [DecidableEq B] [DecidableEq C]
    (e : A ≃ B) (f : B ≃ C) :
    perm K' f * perm K' e = perm K' (e.trans f) := by
  ext i j
  rw [mul_perm_entry]
  rfl

def trim (V : Type) : V × (Unit × Unit) ≃ V :=
  ((Equiv.refl V).prodCongr unitPair).trans (Equiv.prodPUnit V)

def trimSwap (V : Type) : (V × V) × (Unit × Unit) ≃ (V × V) :=
  (trim (V × V)).trans (Equiv.prodComm V V)

variable (R : Q.Ribbon hs)

include R in
theorem unitTrim :
    Q.Support ((.unit : Form b hb (Letter.empty b hb (read_valid b hb))).tensor ((Form.unit (b:=b) (hb:=hb)).dual hs))
      .unit (perm K unitPair) := by
  have h₀ := support_tensor (R.ident (.unit : Form b hb (Letter.empty b hb (read_valid b hb)))) R.dunit.1
  have h₁ := support_comp h₀ (R.runit (.unit : Form b hb (Letter.empty b hb (read_valid b hb)))).1
  convert h₁ using 1
  rw [Matrix.one_kronecker_one,Matrix.mul_one]
  rfl

include R in
theorem trim_support {U : Letter.{0} t (read b)} (u : Form b hb U) :
    Q.Support (u.tensor ((Form.unit (b:=b) (hb:=hb)).tensor ((Form.unit (b:=b) (hb:=hb)).dual hs))) u (perm K (trim U.V)) := by
  have h := support_comp (support_tensor (R.ident u) (unitTrim R)) (R.runit u).1
  rw [LeanK6.TraceBounds.Stage.Bend.perm_prod_left,perm_chain] at h
  exact h

include R in
theorem trim_swap_support {U : Letter.{0} t (read b)} (u : Form b hb U) :
    Q.Support ((u.dual hs |>.tensor u).tensor ((Form.unit (b:=b) (hb:=hb)).tensor ((Form.unit (b:=b) (hb:=hb)).dual hs)))
      ((u.dual hs |>.tensor u).dual hs) (perm K (trimSwap U.V)) := by
  have h₀ := trim_support R ((u.dual hs).tensor u)
  have h₁ := support_tensor (R.ident (u.dual hs)) (R.pivot u).1
  rw [Matrix.one_kronecker_one] at h₁
  have h₂ := support_comp h₁ (R.reverse (u.dual hs) u).2
  rw [Matrix.mul_one] at h₂
  have h := support_comp h₀ h₂
  rw [perm_chain] at h
  exact h


end LeanK6.TraceBounds.External
