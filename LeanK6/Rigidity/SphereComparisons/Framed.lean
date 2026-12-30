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

public import LeanK6.Rigidity.SphereComparisons.Root
public import LeanK6.ColoredSpheres.RibbonOperators.FuseTurn
public import LeanK6.Rigidity.FramedBraids.Units

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 680000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

/-! # Orientation duality with marking frames

The reverse-category action on a dual color inverts its frame scalar. Thus
the doubled action factors through forgetting the individual frames. -/

noncomputable section

open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField LeanK6.TraceBounds.AntipodeTrace LeanK6.PeriodMaps

namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
open DiskBraids Sphere.ColoredDisk.FramedLifts

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[k] SplitAlg k d) (T : Crossing k J)
  (hs : Function.Involutive (antipode k (A := J))) (H : Integral k J)

theorem dualLetter_curl (i : Fin n) :
    (dualLetter e i).act (T.reverse hs).curl =
      (twistUnit e T hs i).val • 1 := by
  apply LinearMap.ext
  intro φ
  change Dual k (letter e i).X at φ
  apply LinearMap.ext
  intro x
  change φ ((letter e i).act (antipode k (T.reverse hs).curl) x) =
    (twistUnit e T hs i).val • φ x
  rw [T.antipode_reverse_curl hs, ← Crossing.twist, twistUnit_eq e T hs i,
    LinearMap.smul_apply, one_apply_eq_self, map_smul]

theorem physicalDual_curl (i : Fin n) :
    (chosenPhysicalDualFamily e hs i).act (T.reverse hs).curl =
      (twistUnit e T hs i).val • 1 := by
  let f := dualColorEquiv e hs i
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := f.surjective y
  calc
    _ = f ((dualLetter e i).act (T.reverse hs).curl x) :=
      (dualColorEquiv_equiv e hs i (T.reverse hs).curl x).symm
    _ = _ := by
      rw [dualLetter_curl, LinearMap.smul_apply, one_apply_eq_self, map_smul,
        LinearMap.smul_apply, one_apply_eq_self]

/-- Simultaneous reading of one frame rotation on the two labels and their product. -/
theorem mirrored_rotations (i : Fin n) :
    (letter e i).act T.curl = (curlUnit e T hs i).val • 1 ∧
    (chosenPhysicalDualFamily e hs i).act (T.reverse hs).curl =
      ((curlUnit e T hs i)⁻¹).val • 1 ∧
    (diagonal e i).act (T.doubled hs).curl = 1 :=
  ⟨curlUnit_eq e T hs i, physicalDual_curl e T hs i, diagonal_curl e T hs i⟩

variable (p : List (Fin n))
local notation "V" => invSpace (Label.act (word e p))
local notation "W" => invSpace (Label.act (doubleWord e p))
local notation "D" => invSpace (Label.act (dualWord e p))

def rightFramed : Γ p →* Module.End k D :=
  framedAction p (twistUnit e T hs) (artinOf (dualLetter e) (T.reverse hs) p)

theorem winding_cancel (z : Fin p.length → ℤ) :
    (∏ i : Fin p.length, (twistUnit e T hs (p.get i)) ^ z i) *
      (∏ i : Fin p.length, (curlUnit e T hs (p.get i)) ^ z i) = 1 := by
  rw [← Finset.prod_mul_distrib]
  simp only [twistUnit, inv_zpow, inv_mul_cancel, Finset.prod_const_one]

theorem reversedInvariantsToDual_framed_eval (g : Γ p) (x : D) (y : V) :
    reversedInvariantsToDual e T hs H p (rightFramed e T hs p g x)
      (CurlFramed e T hs p g y) = reversedInvariantsToDual e T hs H p x y := by
  obtain ⟨b,z,rfl⟩ := braid_wind p g
  have h : windingScalar p (twistUnit e T hs) z * windingScalar p (curlUnit e T hs) z = 1 :=
    winding_cancel e T hs p (fun i => (z i).toAdd)
  rw [rightFramed, CurlFramed, framedAction_pair, framedAction_pair,
    LinearMap.smul_apply, LinearMap.smul_apply, map_smul (reversedInvariantsToDual e T hs H p),
    LinearMap.smul_apply, map_smul,
    smul_smul, ← Units.val_mul, h, Units.val_one, one_smul]
  exact reversedInvariantsToDual_braid_eval e T hs H b x y

theorem reversedInvariantsToDual_framed (g : Γ p) (x : D) :
    reversedInvariantsToDual e T hs H p (rightFramed e T hs p g x) =
      Adjoint.dualAction (CurlFramed e T hs p) g (reversedInvariantsToDual e T hs H p x) := by
  apply LinearMap.ext
  intro y
  have h := reversedInvariantsToDual_framed_eval e T hs H p g x (CurlFramed e T hs p g⁻¹ y)
  rw [← mul_apply_eq_comp (CurlFramed e T hs p g) (CurlFramed e T hs p g⁻¹),
    ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] at h
  exact h

theorem reversedInvariantsToDual_mark (i : Fin p.length) (x : D) :
    reversedInvariantsToDual e T hs H p (rightFramed e T hs p (mark p i) x) =
      Adjoint.dualAction (CurlFramed e T hs p) (mark p i) (reversedInvariantsToDual e T hs H p x) :=
  reversedInvariantsToDual_framed e T hs H p (mark p i) x

/-- Frame scalars cancel on the tensor product, so we can read this representation
directly on the braid obtained by forgetting the frames. -/
def doubleFramed : Γ p →* Module.End k W :=
  (artinOf (diagonal e) (T.doubled hs) p).comp (forget p)

theorem doubleFramed_mark (i : Fin p.length) :
    doubleFramed e T hs p (mark p i) = 1 := by
  rw [doubleFramed, MonoidHom.comp_apply, mark, forget_wind, map_one]

theorem doubleFramed_phase :
    doubleFramed e T hs p =
      framedAction p (fun _ => (1 : kˣ)) (artinOf (diagonal e) (T.doubled hs) p) := by
  apply MonoidHom.ext
  intro g
  obtain ⟨b,z,rfl⟩ := braid_wind p g
  have hz : windingScalar p (fun _ => (1 : kˣ)) z = 1 := by
    change (∏ i : Fin p.length, (1 : kˣ) ^ (z i).toAdd) = 1
    simp
  rw [doubleFramed, MonoidHom.comp_apply, map_mul, forget_braid, forget_wind,
    mul_one, framedAction_pair, hz, Units.val_one, one_smul]

theorem wordProductInvariants_symm_framed (g : Γ p) (x : V) (y : D) :
    doubleFramed e T hs p g ((wordProductInvariants H e p).symm (x ⊗ₜ[k] y)) =
      (wordProductInvariants H e p).symm
        (CurlFramed e T hs p g x ⊗ₜ[k] rightFramed e T hs p g y) := by
  obtain ⟨b,z,rfl⟩ := braid_wind p g
  have h : windingScalar p (curlUnit e T hs) z * windingScalar p (twistUnit e T hs) z = 1 :=
    (mul_comm _ _).trans (winding_cancel e T hs p (fun i => (z i).toAdd))
  rw [doubleFramed, MonoidHom.comp_apply, map_mul, forget_braid, forget_wind,
    mul_one, wordProductInvariants_symm_braid,
    CurlFramed, rightFramed, framedAction_pair, framedAction_pair,
    LinearMap.smul_apply, LinearMap.smul_apply, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_smul, ← Units.val_mul, h, Units.val_one, one_smul] <;> rfl

theorem invariantsToEndomorphisms_framed (g : Γ p) (w : W) :
    invariantsToEndomorphisms e T hs H p (doubleFramed e T hs p g w) =
      Adjoint.conjAction (CurlFramed e T hs p) g (invariantsToEndomorphisms e T hs H p w) := by
  obtain ⟨v,rfl⟩ := (wordProductInvariants H e p).symm.surjective w
  induction v using TensorProduct.inductionOn with
  | add v w hv hw => simp only [map_add,hv,hw]
  | tmul x y =>
    apply LinearMap.ext
    intro z
    rw [wordProductInvariants_symm_framed, invariantsToEndomorphisms_symm_tmul,
      Adjoint.conj_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      invariantsToEndomorphisms_symm_tmul, map_smul, reversedInvariantsToDual_framed]
    rfl

end LeanK6.ColoredSpheres.Braid.RibbonOperators
