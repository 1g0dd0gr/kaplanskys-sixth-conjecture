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

public import LeanK6.TensorNorms.WordNorms.Ledger
public import LeanK6.TensorNorms.FusionNorms.FixedPairCuts

@[expose] public section

/-!
# Uniform constants on the simple labels in K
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

namespace Central
variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t} {Sm : Type}
    {Λ : Labels Sm (Letter.{0} t (read b))} [Fintype Sm] [DecidableEq Sm] {𝓚 : Homs b hb Λ} {N : ℕ}
    (Q : Central 𝓚 N)
    {U V W Z : Letter.{0} t (read b)}


abbrev Shape (Sm : Type) := Sm ⊕ (Sm × Sm)

def small : Shape Sm → Letter.{0} t (read b)
  | .inl i => Λ i
  | .inr (i,j) => Letter.tensor b hb (read_valid b hb) (Λ i) (Λ j)

def shape (a : Shape Sm) : Form b hb Λ (small (hb := hb) (Λ := Λ) a) :=
  match a with
  | .inl i => .atom i
  | .inr (i,j) => .tensor (.atom i) (.atom j)

def Perfect (b : Basis ι (Local p) H) (_hb : Fits b t) : Prop :=
  ∀ U V : Letter.{0} t (read b), ∃ e : arrows V.R U.R ≃ₗ[Local p] Dual (Local p) (arrows U.R V.R),
    ∀ f g, e f g = Matrix.trace (f.val * g.val)

structure Ledger (Q : Central 𝓚 N) where
  C : ℝ
  pos : 0 ≤ C
  perfect : Perfect b hb
  rows : ν p ((N : Local p)^2) ≤ C
  tiny : ∀ a b' (f : 𝓚.hom (shape a) (shape b')),
    Bound (((-C : ℝ) : WithTop ℝ) + Q.r (shape a) (shape b') f) f.val
  test : ∀ i j (x : (Λ j).V) (y : (Λ i).V),
    ∃ g : arrows (Λ j).R (Λ i).R,
      Bound (((-C : ℝ) : WithTop ℝ)) g.val ∧
      ∀ f : arrows (Λ i).R (Λ j).R, Matrix.trace (g.val*f.val) = f.val x y

theorem table_entries (u : Form b hb Λ U) (v : Form b hb Λ V) :
    ∃ c : ℝ, ∀ f : 𝓚.hom u v,
      Bound (((-c : ℝ) : WithTop ℝ) + Q.r u v f) f.val :=
  distance (Q.norm u v) (𝓚.hom u v).subtype Subtype.val_injective

theorem tests (h : Perfect b hb) (i j : Sm) :
    ∃ c : ℝ, ∀ (x : (Λ j).V) (y : (Λ i).V),
      ∃ g : arrows (Λ j).R (Λ i).R,
        Bound (((-c : ℝ) : WithTop ℝ)) g.val ∧
        ∀ f : arrows (Λ i).R (Λ j).R, Matrix.trace (g.val*f.val) = f.val x y := by
  obtain ⟨e,he⟩ := h (Λ i) (Λ j)
  let l (x : (Λ j).V) (y : (Λ i).V) : Dual (Local p) (arrows (Λ i).R (Λ j).R) :=
    { toFun := fun f => f.val x y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let g (x y) := e.symm (l x y)
  obtain ⟨c,hc⟩ := common_lower
    (fun a : (Λ j).V × (Λ i).V × (Λ i).V × (Λ j).V =>
      ν p ((g a.1 a.2.1).val a.2.2.1 a.2.2.2))
  refine ⟨c,fun x y => ⟨g x y,fun a b' => hc (x,y,a,b'),fun f => ?_⟩⟩
  rw [← he]
  exact LinearMap.congr_fun (e.apply_symm_apply (l x y)) f

theorem ledger (h : Perfect b hb) : Nonempty (Q.Ledger) := by
  classical
  choose c hc using fun a b' : Shape Sm =>
    Q.fixed_entries_through_simples (shape a) (shape b')
  choose d' hd using fun i j : Sm => tests h i j
  obtain ⟨r,hr⟩ := (Set.finite_range (fun a : Shape Sm × Shape Sm => c a.1 a.2)).bddAbove
  obtain ⟨s,hs⟩ := (Set.finite_range (fun a : Sm × Sm => d' a.1 a.2)).bddAbove
  obtain ⟨q,hq⟩ := WithTop.ne_top_iff_exists.mp
    ((ν p).ne_top_iff.mpr (pow_ne_zero 2 (Nat.cast_ne_zero.mpr Q.hN)))
  let C := max 0 (max q (max r s))
  refine ⟨C,le_max_left _ _,h,?_,?_,?_⟩
  · rw [← hq]
    exact WithTop.coe_le_coe.mpr ((le_max_left _ _).trans (le_max_right _ _))
  · intro a b' f
    have h' : c a b' ≤ r := hr (Set.mem_range_self (a,b'))
    have hm : c a b' ≤ C := h'.trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    exact (hc a b' f).mono (add_le_add_left (WithTop.coe_le_coe.mpr (neg_le_neg hm)) _)
  · intro i j x y
    obtain ⟨g,hg,ht⟩ := hd i j x y
    have h' : d' i j ≤ s := hs (Set.mem_range_self (i,j))
    have hm : d' i j ≤ C := h'.trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    exact ⟨g,hg.mono (WithTop.coe_le_coe.mpr (neg_le_neg hm)),ht⟩

end Central
end LeanK6.Power.Half.Double.Fus
