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

public import LeanK6.ColoredSpheres.RibbonOperators.ProjectRows
public import LeanK6.ColoredSpheres.RibbonOperators.AdjacentRaw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Raw cyclic and adjacent mergers give the entire five-term Hochschild boundary -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral
universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]

open LeanK6.PeriodMaps LeanK6.PeriodMaps.Family
variable {I : Type} [DecidableEq I] (C : I → Label k J) (T : Crossing k J)
local notation "U" => fun p => Label.X (wordOf C p)
local notation "α" => fun p => Label.act (wordOf C p)
local notation "B" => DiskAlg C T
local notation "χ" => diskAct C T
local notation "π₀" => single C T
local notation "Pₘ" => pieces C T
local notation "Aₘ" => multiAction C T
local notation "F₄" => bundles C T
local notation "F₅" => chamber C T
local notation "A₄" => multiAction C T 3
local notation "A₅" => multiAction C T 4

open LeanK6.PeriodMaps.Unpack

theorem readRows_adj (m : ℕ) (i : (Pₘ (m+1)).index) (l : ℕ) (x : (Pₘ (m+1)).leaf i) :
    face k B m l (readRows C T (m+1) i x) =
      readRows C T m (adjIndex C T m i l) (adjRaw C T m i l x) := by
  induction m generalizing l with
  | zero =>
    obtain ⟨p,q⟩ := i
    change U p ⊗[k] U q at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => exact single_mul C T p q x y
  | succ m ih =>
    obtain ⟨p,i⟩ := i
    change U p ⊗[k] (Pₘ (m+1)).leaf i at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y =>
      cases l with
      | succ l => exact congrArg (fun w => π₀ p x ⊗ₜ[k] w) (ih i l y)
      | zero =>
        obtain ⟨q,i⟩ := i
        change U q ⊗[k] (Pₘ m).leaf i at y
        induction y using TensorProduct.inductionOn with
        | add y z hy hz => simp only [TensorProduct.tmul_add,map_add,hy,hz]
        | tmul y z =>
          change Unpack.merge k B (Payload k B m)
            (π₀ p x ⊗ₜ[k] (π₀ q y ⊗ₜ[k] readRows C T m i z)) = _
          rw [merge_apply,single_mul]
          rfl

theorem glue_face (i : (F₅).index) (b : Fin 4) (x : invSpace ((A₅).src i)) :
    face k B 3 b.val ((F₅).q i x.val) =
      (F₄).q (RibbonOperators.merge C T i b.castSucc) (glue C T i b.castSucc x).val := by
  fin_cases b
  · exact readRows_adj C T 3 i 0 x.val
  · exact readRows_adj C T 3 i 1 x.val
  · exact readRows_adj C T 3 i 2 x.val
  · exact readRows_adj C T 3 i 3 x.val

theorem glue_last (hs : Function.Involutive (antipode k (A:=J)))
    (ht : χ T.curl = 1) (i : (F₅).index) (x : invSpace ((A₅).src i)) :
    lastFace k B 3 ((F₅).q i x.val) =
      (F₄).q (RibbonOperators.merge C T i 4) (glue C T i 4 x).val := by
  have hx : (F₅).q i x.val ∈ invSpace (tensorAct χ 4) :=
    (onInv _ _ _ ((A₅).q i) x).property
  change face k B 3 0 (peel k B 3 ((F₅).q i x.val)) = _
  rw [← spin_fixed χ T hs ht 3 _ hx,turn5_spin]
  exact readRows_adj C T 3 (shiftRows C T 3 i) 0 (turn5 C T i x).val

theorem glue_boundary (hs : Function.Involutive (antipode k (A:=J)))
    (ht : χ T.curl = 1) (i : (F₅).index) (x : invSpace ((A₅).src i)) :
    b₄ k B ((F₅).q i x.val) =
    (F₄).q (RibbonOperators.merge C T i 0) (glue C T i 0 x).val -
    (F₄).q (RibbonOperators.merge C T i 1) (glue C T i 1 x).val +
    (F₄).q (RibbonOperators.merge C T i 2) (glue C T i 2 x).val -
    (F₄).q (RibbonOperators.merge C T i 3) (glue C T i 3 x).val +
    (F₄).q (RibbonOperators.merge C T i 4) (glue C T i 4 x).val := by
  rw [faces₄,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.sub_apply]
  erw [glue_last C T hs ht i x,glue_face C T i 0 x,glue_face C T i 1 x,
    glue_face C T i 2 x,glue_face C T i 3 x]
  rfl

end RibbonOperators
end LeanK6.ColoredSpheres.Braid
