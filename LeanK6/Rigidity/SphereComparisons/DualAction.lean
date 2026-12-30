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

public import LeanK6.Rigidity.SphereComparisons.ChooseDual

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 6300
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5500

open Module
open scoped Matrix

noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral

namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
variable {k J I : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  (C D : I → Label k J)
  (f : ∀ i : I, (C i).X ≃ₗ[k] (D i).X)

theorem pointwiseTransport_change
    {p q : List I} (h : p = q) (x : (wordOf C p).X) :
    wordOf_pointwiseTransport C D f q (changeOf C h x) =
      changeOf D h (wordOf_pointwiseTransport C D f p x) := by
  subst q
  rfl

theorem wordOf_pointwiseTransport_cons_read (i : I) (p : List I)
    (x : (C i).X) (y : (wordOf C p).X) :
    wordOf_pointwiseTransport C D f (i :: p) (x ⊗ₜ[k] y) =
      f i x ⊗ₜ[k] wordOf_pointwiseTransport C D f p y := by
  change (TensorProduct.congr (f i)
      (wordOf_pointwiseTransport C D f p)) (x ⊗ₜ[k] y) = _
  exact TensorProduct.congr_tmul (f i)
    (wordOf_pointwiseTransport C D f p) x y

theorem pointwiseTransport_join (p q : List I) :
    ∀ (x : (wordOf C p).X) (y : (wordOf C q).X),
      wordOf_pointwiseTransport C D f (p ++ q)
          (joinOf C p q (x ⊗ₜ[k] y)) =
        joinOf D p q
          (wordOf_pointwiseTransport C D f p x ⊗ₜ[k]
            wordOf_pointwiseTransport C D f q y) := by
  induction p with
  | nil =>
    intro x y
    change k at x
    rw [join_nil C, join_nil D]
    change wordOf_pointwiseTransport C D f q (x • y) =
      x • wordOf_pointwiseTransport C D f q y
    exact map_smul (wordOf_pointwiseTransport C D f q) x y
  | cons i p ih =>
    intro x y
    change (C i).X ⊗[k] (wordOf C p).X at x
    induction x using TensorProduct.induction_on with
    | zero =>
      simp only [TensorProduct.zero_tmul, map_zero]
    | tmul u v =>
      rw [join_cons C i p q u v y]
      change wordOf_pointwiseTransport C D f (i :: (p ++ q))
        (u ⊗ₜ[k] joinOf C p q (v ⊗ₜ[k] y)) = _
      calc
        _ = f i u ⊗ₜ[k] wordOf_pointwiseTransport C D f (p ++ q)
              (joinOf C p q (v ⊗ₜ[k] y)) :=
          wordOf_pointwiseTransport_cons_read C D f i (p ++ q)
            u (joinOf C p q (v ⊗ₜ[k] y))
        _ = f i u ⊗ₜ[k] joinOf D p q
              (wordOf_pointwiseTransport C D f p v ⊗ₜ[k]
                wordOf_pointwiseTransport C D f q y) :=
          congrArg (fun z : (wordOf D (p ++ q)).X => f i u ⊗ₜ[k] z) (ih v y)
        _ = joinOf D (i :: p) q
              ((f i u ⊗ₜ[k] wordOf_pointwiseTransport C D f p v) ⊗ₜ[k]
                wordOf_pointwiseTransport C D f q y) :=
          (join_cons D i p q (f i u) (wordOf_pointwiseTransport C D f p v)
            (wordOf_pointwiseTransport C D f q y)).symm
        _ = _ :=
          congrArg (fun z : (wordOf D (i :: p)).X => joinOf D (i :: p) q
            (z ⊗ₜ[k] wordOf_pointwiseTransport C D f q y))
            (wordOf_pointwiseTransport_cons_read C D f i p u v).symm
    | add u v hu hv =>
      simp only [TensorProduct.add_tmul, map_add, hu, hv]

theorem pointwiseTransport_singleton
    (i : I) (x : (C i).X) :
    wordOf_pointwiseTransport C D f [i]
      ((TensorProduct.rid k (C i).X).symm x) =
        (TensorProduct.rid k (D i).X).symm (f i x) := by
  rw [TensorProduct.rid_symm_apply, TensorProduct.rid_symm_apply,
    wordOf_pointwiseTransport_cons_read C D f i []]
  rfl

end LeanK6.ColoredSpheres.Braid.RibbonOperators

namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ}
  (e : J ≃ₐ[k] SplitAlg k d)
  (hs : Function.Involutive (antipode k (A := J)))

theorem dualWordAmbientEquiv_cons_functional_pair
    (i : Fin n) (p : List (Fin n))
    (a : Dual k (word e p).X) (b : Dual k (letter e i).X) :
    let D := chosenPhysicalDualFamily e hs
    let v := dualColorEquiv e hs i b
    dualWordAmbientEquiv e hs (i :: p)
        (sameReverseDualPair (k := k) (a ⊗ₜ[k] b)) =
      changeOf D (List.reverse_cons (a := i) (as := p)).symm
        (joinOf D p.reverse [i]
          (dualWordAmbientEquiv e hs p a ⊗ₜ[k]
            (TensorProduct.rid k (D i).X).symm v)) := by
  dsimp only
  let C0 := dualSimpleLabel ∘ letter e
  let D := chosenPhysicalDualFamily e hs
  let f := dualColorEquiv e hs
  let h : p.reverse ++ [i] = (i :: p).reverse :=
    (List.reverse_cons (a := i) (as := p)).symm
  let P := reverseDualWordCarrier (letter e) p
  let U := sameReverseDualPair (k := k) (V := (letter e i).X)
    (W := (word e p).X)
  change wordOf_pointwiseTransport C0 D f (i :: p).reverse
    (changeOf C0 h (joinOf C0 p.reverse [i]
      (TensorProduct.congr P (TensorProduct.rid k (Dual k (letter e i).X)).symm
        (U.symm (U (a ⊗ₜ[k] b)))))) =
      changeOf D h (joinOf D p.reverse [i]
        (wordOf_pointwiseTransport C0 D f p.reverse (P a) ⊗ₜ[k]
          (TensorProduct.rid k (D i).X).symm (f i b)))
  rw [LinearEquiv.symm_apply_apply, TensorProduct.congr_tmul,
    pointwiseTransport_change, pointwiseTransport_join]
  have hsingleton :
      wordOf_pointwiseTransport C0 D f [i]
          ((TensorProduct.rid k (Dual k (letter e i).X)).symm b) =
        (TensorProduct.rid k (D i).X).symm (f i b) :=
    pointwiseTransport_singleton C0 D f i (show (C0 i).X from b)
  exact congrArg (fun z : (wordOf D [i]).X =>
    changeOf D h (joinOf D p.reverse [i]
      (wordOf_pointwiseTransport C0 D f p.reverse (P a) ⊗ₜ[k] z))) hsingleton

def physicalColorCap (i : Fin n) :
    (wordOf (chosenPhysicalDualFamily e hs) [i]).X ⊗[k] (letter e i).X →ₗ[k] k :=
  TensorProduct.lift ((dualColorEquiv e hs i).symm.toLinearMap.comp
    (TensorProduct.rid k (chosenPhysicalDualFamily e hs i).X).toLinearMap)

theorem physicalColorCap_tmul (i : Fin n)
    (s : (wordOf (chosenPhysicalDualFamily e hs) [i]).X) (x : (letter e i).X) :
    physicalColorCap e hs i (s ⊗ₜ[k] x) =
      (let g : Dual k (letter e i).X :=
        (dualColorEquiv e hs i).symm
          (TensorProduct.rid k (chosenPhysicalDualFamily e hs i).X s)
       g x) := by
  rw [physicalColorCap, TensorProduct.lift.tmul] <;> rfl

def physicalReverseConsJoin (i : Fin n) (p : List (Fin n)) :
    (wordOf (chosenPhysicalDualFamily e hs) p.reverse).X ⊗[k] (wordOf (chosenPhysicalDualFamily e hs) [i]).X ≃ₗ[k] (wordOf (chosenPhysicalDualFamily e hs) (i :: p).reverse).X :=
  (joinOf (chosenPhysicalDualFamily e hs) p.reverse [i]).trans
    (changeOf (chosenPhysicalDualFamily e hs) (List.reverse_cons (a := i) (as := p)).symm)

theorem dualWordAmbientEquiv_symm_cons_exact
    (i : Fin n) (p : List (Fin n)) (u : (wordOf (chosenPhysicalDualFamily e hs) p.reverse).X) (s : (wordOf (chosenPhysicalDualFamily e hs) [i]).X) :
    (dualWordAmbientEquiv e hs (i :: p)).symm
          (physicalReverseConsJoin e hs i p (u ⊗ₜ[k] s)) =
      sameReverseDualPair (k := k)
        ((dualWordAmbientEquiv e hs p).symm u ⊗ₜ[k]
          (dualColorEquiv e hs i).symm
            (TensorProduct.rid k (chosenPhysicalDualFamily e hs i).X s)) := by
  apply (dualWordAmbientEquiv e hs (i :: p)).injective
  rw [LinearEquiv.apply_symm_apply]
  symm
  have hh := dualWordAmbientEquiv_cons_functional_pair e hs i p
    ((dualWordAmbientEquiv e hs p).symm u)
    ((dualColorEquiv e hs i).symm (TensorProduct.rid k (chosenPhysicalDualFamily e hs i).X s))
  simpa only [physicalReverseConsJoin, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] using hh

/-- Independent nested contraction in the paper's left evaluation order. -/
def physicalWordEval :
    ∀ p : List (Fin n), (wordOf (chosenPhysicalDualFamily e hs) p.reverse).X ⊗[k] (word e p).X →ₗ[k] k
  | [] => LinearMap.mul' k k
  | i :: p =>
    let T := (word e p).X
    let S := (wordOf (chosenPhysicalDualFamily e hs) [i]).X
    let X := (letter e i).X
    let M := (wordOf (chosenPhysicalDualFamily e hs) p.reverse).X
    let capInside : S ⊗[k] (X ⊗[k] T) →ₗ[k] T :=
      (TensorProduct.lid k T).toLinearMap.comp
        ((TensorProduct.map (physicalColorCap e hs i)
            (LinearMap.id : T →ₗ[k] T)).comp
          (TensorProduct.assoc k S X T).symm.toLinearMap)
    (physicalWordEval p).comp
      ((TensorProduct.map (LinearMap.id : M →ₗ[k] M) capInside).comp
        ((TensorProduct.assoc k M S (X ⊗[k] T)).toLinearMap.comp
          (TensorProduct.map (physicalReverseConsJoin e hs i p).symm.toLinearMap
            (LinearMap.id : X ⊗[k] T →ₗ[k] X ⊗[k] T))))

theorem physicalWordEval_cons_tmul
    (i : Fin n) (p : List (Fin n)) (u : (wordOf (chosenPhysicalDualFamily e hs) p.reverse).X) (s : (wordOf (chosenPhysicalDualFamily e hs) [i]).X)
    (x : (letter e i).X) (y : (word e p).X) :
    physicalWordEval e hs (i :: p)
        (physicalReverseConsJoin e hs i p (u ⊗ₜ[k] s)
          ⊗ₜ[k] (x ⊗ₜ[k] y)) =
      physicalColorCap e hs i (s ⊗ₜ[k] x) *
        physicalWordEval e hs p (u ⊗ₜ[k] y) := by
  simp only [physicalWordEval, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul, TensorProduct.lid_tmul]
  change physicalWordEval e hs p
    (u ⊗ₜ[k] (physicalColorCap e hs i (s ⊗ₜ[k] x) • y)) = _
  rw [TensorProduct.tmul_smul, map_smul, smul_eq_mul]

theorem physicalWordEval_eq_lift_inverse_Ambient (p : List (Fin n)) :
    physicalWordEval e hs p =
      TensorProduct.lift (dualWordAmbientEquiv e hs p).symm.toLinearMap := by
  induction p with
  | nil =>
    apply TensorProduct.ext'
    intro z x
    change k at z x
    rw [TensorProduct.lift.tmul]
    change z * x = x * z
    exact mul_comm z x
  | cons i p ih =>
    apply TensorProduct.ext'
    intro z x
    obtain ⟨r, rfl⟩ := (physicalReverseConsJoin e hs i p).surjective z
    induction r using TensorProduct.inductionOn with
    | add r s hr hs' =>
      simp only [map_add, TensorProduct.add_tmul, hr, hs']
    | tmul u s =>
      change (letter e i).X ⊗[k] (word e p).X at x
      induction x using TensorProduct.inductionOn with
      | add x y hx hy =>
        simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | tmul x y =>
        rw [physicalWordEval_cons_tmul, TensorProduct.lift.tmul,
          LinearEquiv.coe_toLinearMap, dualWordAmbientEquiv_symm_cons_exact]
        let F : Dual k (word e p).X := (dualWordAmbientEquiv e hs p).symm u
        let H : Dual k (letter e i).X :=
          (dualColorEquiv e hs i).symm
            (TensorProduct.rid k (chosenPhysicalDualFamily e hs i).X s)
        change physicalColorCap e hs i (s ⊗ₜ[k] x) *
            physicalWordEval e hs p (u ⊗ₜ[k] y) =
          (sameReverseDualPair (k := k) (V := (letter e i).X) (W := (word e p).X)
            (F ⊗ₜ[k] H)) (x ⊗ₜ[k] y)
        have hH : physicalColorCap e hs i (s ⊗ₜ[k] x) = H x :=
          physicalColorCap_tmul e hs i s x
        have hF : physicalWordEval e hs p (u ⊗ₜ[k] y) = F y := by
          rw [ih, TensorProduct.lift.tmul] <;> rfl
        calc
          _ = H x * F y := congrArg₂ (fun a b : k => a * b) hH hF
          _ = _ := (sameReverseDualPair_tmul (k := k) (V := (letter e i).X)
            (W := (word e p).X) F H x y).symm
end LeanK6.ColoredSpheres.Braid.RibbonOperators
end
