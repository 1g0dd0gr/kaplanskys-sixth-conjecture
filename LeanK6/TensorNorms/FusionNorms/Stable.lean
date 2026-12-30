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

public import LeanK6.TensorNorms.WordNorms.Stable
public import LeanK6.TensorNorms.FusionNorms.Coarse

@[expose] public section

/-!
# Composition and tensor identities for the stable norm in K
-/


set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 4900
namespace LeanK6.Power.Half.Double.Fus
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.TraceBounds.Center LeanK6.Flag.TensorSlots
open scoped Kronecker


namespace Central.Ledger
open Wave Powering
variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t} {Sm : Type}
    {Λ : Labels Sm (Letter.{0} t (read b))} [Fintype Sm] [DecidableEq Sm] {𝓚 : Homs b hb Λ} {N : ℕ}
    {Q : Central 𝓚 N}
    (L : Q.Ledger)
    {U V W Z : Letter.{0} t (read b)}

    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}

def cost (u : Form b hb Λ U) (v : Form b hb Λ V) :=
  (words Q u v).stable (42*L.C)

theorem cost_comp (hQ : Q.Ribbon hs) (u : Form b hb Λ U) (v : Form b hb Λ V)
    (w : Form b hb Λ W) (g : arrows V.R W.R) (f : arrows U.R V.R) :
    L.cost v w g + L.cost u v f ≤ L.cost u w ⟨g.val * f.val,arrows.comp g.property f.property⟩ := by
  apply (L.coarse hQ v w).stable_lower (L.coarse hQ u v) (L.coarse hQ u w) _ _ _ (D := 0)
  intro k
  rw [WithTop.coe_zero,zero_add]
  have e := Q.price_comp (label u k) (label v k) (label w k)
    (tower b hb V W k (fun _ => g)) (tower b hb U V k (fun _ => f))
  rw [tower_comp] at e
  exact e

theorem cost_tensor (hQ : Q.Ribbon hs) (u : Form b hb Λ U) (v : Form b hb Λ V)
    (w : Form b hb Λ W) (z' : Form b hb Λ Z) (f : arrows U.R V.R) (g : arrows W.R Z.R) :
    L.cost (u.tensor w) (v.tensor z') (product b hb f g) = L.cost u v f + L.cost w z' g := by
  have h (k : ℕ) := L.near hQ (label u k) (label v k) (label w k) (label z' k)
    (label (u.tensor w) k) (label (v.tensor z') k) _ _ _
    (tower_mem (fun _ : Fin k => f)) (tower_mem (fun _ : Fin k => g))
    (array_tensor_pure hQ u v w z' f g k)
  exact (L.coarse hQ u v).stable_product (L.coarse hQ w z')
    (L.coarse hQ (u.tensor w) (v.tensor z')) f g (product b hb f g)
    (D := 42*L.C) (E := 42*L.C) (fun k => (h k).1) (fun k => (h k).2)

theorem basic (hQ : Q.Ribbon hs) (u : Form b hb Λ U) (v : Form b hb Λ V)
    (f : 𝓚.hom u v) (k : ℕ) :
    ∃ h : tower b hb U V k (fun _ => ⟨f.val,𝓚.arr f.property⟩) ∈
        𝓚.hom (label u k) (label v k),
      k • Q.r u v f ≤ Q.r (label u k) (label v k) ⟨_,h⟩ := by
  induction k with
  | zero =>
    rw [zero_smul]
    exact hQ.ident .unit
  | succ k ih =>
    obtain ⟨h,hf⟩ := ih
    refine ⟨𝓚.tensor f.property h,?_⟩
    rw [succ_nsmul']
    exact (add_le_add_right hf _).trans (Q.tensor u v (label u k) (label v k) f ⟨_,h⟩)

theorem incoming (hQ : Q.Ribbon hs) (u : Form b hb Λ U) (v : Form b hb Λ V)
    (f : 𝓚.hom u v) (k : ℕ) :
    k • Q.r u v f ≤ ((2*L.C : ℝ) : WithTop ℝ) +
      (words Q u v).pure ⟨f.val,𝓚.arr f.property⟩ k := by
  obtain ⟨h,hf⟩ := basic hQ u v f k
  exact hf.trans ((debt _).mp (L.central (label u k) (label v k) ⟨_,h⟩))

theorem cost_central (hQ : Q.Ribbon hs) (u : Form b hb Λ U) (v : Form b hb Λ V) (f : 𝓚.hom u v) :
    Q.r u v f ≤ L.cost u v ⟨f.val,𝓚.arr f.property⟩ :=
  (L.coarse hQ u v).incoming _ _ (L.incoming hQ u v f)

theorem cost_unit (hQ : Q.Ribbon hs) :
    L.cost .unit .unit ⟨1,arrows.ident _⟩ = 0 := by
  let I := Letter.empty b hb (read_valid b hb)
  let u : Form b hb Λ I := .unit
  let f : 𝓚.hom .unit .unit := ⟨1,(hQ.ident u).maps⟩
  have h : 0 ≤ Q.r u u f := (hQ.ident u).val _
  apply (L.coarse hQ u u).unit_value _ (D := 2*L.C) (E := 0)
  · exact fun k => (nsmul_nonneg h k).trans (L.incoming hQ u u f k)
  · intro k
    have tr : Matrix.trace (tower b hb I I k (fun _ => ⟨1,arrows.ident _⟩)) = 1 := by
      induction k with
      | zero => change Matrix.trace (1 : Matrix Unit Unit (Local p)) = 1; simp
      | succ k ih =>
        change Matrix.trace ((1 : Matrix Unit Unit (Local p)) ⊗ₖ
          tower b hb I I k (fun _ => ⟨1,arrows.ident _⟩)) = _
        rw [Matrix.trace_kronecker,ih]
        simp
    have e := Q.price_trace (label u k) (tower b hb I I k (fun _ => ⟨1,arrows.ident _⟩))
    rw [tr,(ν p).map_one] at e
    exact e

end Central.Ledger
end LeanK6.Power.Half.Double.Fus
