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

public import LeanK6.Rigidity.PeriodMaps.WordIncidence
public import LeanK6.Rigidity.PeriodMaps.PrimitiveValues
public import LeanK6.ColoredSpheres.RibbonOperators.Glue
public import LeanK6.ColoredSpheres.RibbonOperators.GlueHits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000
set_option synthInstance.maxSize 7200
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5600

/-!
§§4.2–4.4. Clutching comparisons on raw invariant tensors. The edge of the five-point
chamber is compared to the four-point interval by the merge map of words. On the final
edge this map rotates the ribbon before merging. These comparisons precede the disk
quotient.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Family
open Module TensorProduct
open LeanK6.TraceBounds.AntipodeTrace LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open Selection Unpack Atlas Pentagon InvariantIntegral FourFaces
open LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar

variable {k : Type} [Field k] [CharZero k] {J : Type*} [Ring J] [HopfAlgebra k J]
  {ι : Type} [DecidableEq ι] [Fintype ι] (C : ι → Label k J) (T : Crossing k J)
  (α : ι → ℕ) (μ : Integral k J)
  {X : Type} [AddCommGroup X] [Module k X] {G : Type*} [Group G]
  (u : Period k G (Dual k X)) {r : ℕ}
local notation "B" => DiskAlg C T
local notation "χ" => diskAct C T
local notation "A₄" => multiAction C T 3
local notation "A₅" => multiAction C T 4
local notation "F₄" => bundles C T
local notation "F₅" => chamber C T
local notation "π₀" => single C T
local notation "act₀" => fun p => Label.act (wordOf C p)

section Unit
variable (a b c d : List ι)

def units4 (u : invSpace (act₀ a)) (v : invSpace (act₀ b))
    (w : invSpace (act₀ c)) (z : invSpace (act₀ d)) :
    invSpace ((A₄).src (a,b,c,d)) :=
  ⟨u.val ⊗ₜ[k] (v.val ⊗ₜ[k] (w.val ⊗ₜ[k] z.val)),
    tensor_inv _ _ u.property (tensor_inv _ _ v.property
      (tensor_inv _ _ w.property z.property))⟩

theorem units4_val (u : invSpace (act₀ a)) (v : invSpace (act₀ b))
    (w : invSpace (act₀ c)) (z : invSpace (act₀ d)) :
    (F₄).q (a,b,c,d) (units4 C T a b c d u v w z).val =
      word4 (k:=k) (π₀ a u.val) (π₀ b v.val) (π₀ c w.val) (π₀ d z.val) := by
  rw [bundles_q]
  exact cast4_pure (π₀ a) (π₀ b) (π₀ c) (π₀ d) u.val v.val w.val z.val

end Unit

def road : Fin 5 → Σ a b : Point, Path a b
  | 0 => ⟨_, _, ea⟩
  | 1 => ⟨_, _, ab⟩
  | 2 => ⟨_, _, bc⟩
  | 3 => ⟨_, _, cd⟩
  | 4 => ⟨_, _, de⟩

variable {H : Type} [Group H]
  (d : Complementary (multiAction C T 3) r) (e : Primitives (multiAction C T 4) H Point)
local notation "D₄" => descended C T 3 μ d
local notation "D₅" => descended C T 4 μ e
local notation "M" => RibbonOperators.merge C T
local notation "U" => RibbonOperators.glue C T

structure RawIncidence : Prop where
  rotate : ∀ i, hits C T 3 α i → ∀ x : invSpace ((A₄).src i),
    edgeAgreement (onRow C T 3 d i x) (onRow C T 3 d (cycle C T i) (turn C T i x))
      standard standard.symm
  label : ∀ a b c l : List ι, hits C T 3 α (a,b,c,l) →
    ∀ (v : invSpace (act₀ a)) (w : invSpace (act₀ b))
      (x : invSpace (act₀ c)) (z : invSpace (act₀ l)),
      Nonempty (ScalarSection u (d.p (a,b,c,l)) (d.L (a,b,c,l)) (units4 C T a b c l v w x z))
  clutch : ∀ i, hits C T 4 α i → ∀ (b : Fin 5) (x : invSpace ((A₅).src i)),
    edgeAgreement (onRow C T 3 d (M i b) (U i b x)) (onRow C T 4 e i x)
      (parameter b) (road b).2.2

theorem RawIncidence.side (h : RawIncidence C T α u d e)
    (i : (F₅).index) (hi : hits C T 4 α i) (b : Fin 5) (x : invSpace ((A₅).src i))
    (z : Payload k B 3) (hz : z = (F₄).q (M i b) (U i b x).val) :
    Form.Compare D₄ D₅ (value k z) (value k ((F₅).q i x.val))
      (parameter b) (road b).2.2 :=
  compare_rows C T 3 μ d e (M i b) (U i b x) i x (parameter b) (road b).2.2
    z hz _ rfl (h.clutch i hi b x)

variable (hs : Function.Involutive (HopfAlgebra.antipode k (A:=J))) (ht : diskAct C T T.curl = 1)

include hs ht in
theorem RawIncidence.incidence (h : RawIncidence C T α u d e) :
    Incidence C T α u r D₄ D₅ where
  turn i hi x :=
    compare_rows C T 3 μ d d i x (cycle C T i) (turn C T i x) standard standard.symm
      _ rfl _ (turn_spin C T i x) (h.rotate i hi x)
  label a b c l hl v w x z := by
    obtain ⟨p⟩ := h.label a b c l hl v w x z
    rw [← units4_val C T a b c l v w x z]
    exact paired_germ C T μ u d _ _ p
  edge i hi x :=
    ⟨h.side C T α μ u d e i hi 0 x _ (glue_face C T i 0 x),
     h.side C T α μ u d e i hi 1 x _ (glue_face C T i 1 x),
     h.side C T α μ u d e i hi 2 x _ (glue_face C T i 2 x),
     h.side C T α μ u d e i hi 3 x _ (glue_face C T i 3 x),
     h.side C T α μ u d e i hi 4 x _ (glue_last C T hs ht i x)⟩

end LeanK6.PeriodMaps.Family
