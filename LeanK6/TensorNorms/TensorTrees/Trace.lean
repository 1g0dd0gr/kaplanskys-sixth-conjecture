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

public import LeanK6.TensorNorms.TensorTrees.Bridge
public import LeanK6.TensorNorms.TensorTrees.RibbonTrace

/-! # Limit of the ordinary trace on an arbitrary tensor word -/
@[expose] public section
noncomputable section
namespace LeanK6.Tree
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Module Matrix
open LeanK6.Simple LeanK6.Exhaust LeanK6.Structure LeanK6.Rigidity LeanK6.Ultra LeanK6.Tower
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra copies Copies.product Copies.singleton Copies.family Copies.flip Copies.together
set_option maxHeartbeats 180000
set_option maxRecDepth 4500

variable {p : ℕ} [Fact p.Prime] {S H J ι : Type}
    [Ring H] [HopfAlgebra (PadicAlgCl p) H] [Ring J] [HopfAlgebra (Local p) J]
    [Fintype ι] [DecidableEq ι] {t : Table ι} [Fintype S] [DecidableEq S]
    {b : Basis ι (PadicAlgCl p) H} {c : Basis ι (Local p) J}
    (hb : Fits b t) (hc : Fits c t)
    (hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H)))
    (hs' : Function.Involutive (HopfAlgebra.antipode (Local p) (A := J)))
    (L : S → Letter.{0} t (read b)) (L' : S → Letter.{0} t (read c))
    (D : Shape S) (F : Rules S)
local notation "k" => PadicAlgCl p
local notation "K" => Local p

namespace Bridge
variable {hb hc hs hs' L L' D F} (R : Bridge hb hc hs hs' L L' D F)
local notation "X" => W.obj hs L hb
local notation "Y" => W.obj hs' L' hc


open Filter

include R in
theorem card_limit (a : S) :
    Lim (fun _ => (Fintype.card (L a).V : k)) (Fintype.card (L' a).V : K) := by
  obtain ⟨z,_,_,hx,hy⟩ := R.twist_scalar_limit a
  have he := R.trace_twist (.atom a)
  rw [hx,hy,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_one,Matrix.trace_one] at he
  have h := (Lim.const ((z : k)⁻¹)).mul he
  simpa only [W.obj,smul_eq_mul,map_inv₀,inv_mul_cancel_left₀ z.ne_zero,
    inv_mul_cancel_left₀ ((map_ne_zero (base k)).mpr z.ne_zero)] using h

theorem trace_limit (u : W S)
    {f : ℕ → Maps (X u) (X u)} {g : Maps (Y u) (Y u)}
    (h : R.Correspond u u f g) : Lim (fun n => Matrix.trace (f n).val) (Matrix.trace g.val) := by
  have he (n : ℕ) := (R.start n u).trace_repr (R.stage n).family (f n)
  have he' := (R.finish u).trace_repr R.limit.family g
  simp_rw [he,he']
  apply Lim.sum
  intro a
  apply Lim.sum
  intro i
  exact (h ⟨a,i,i⟩).mul (R.card_limit a)

theorem trace_product (u v : W S)
    {f : ℕ → Maps (X u) (X v)} {g : Maps (Y u) (Y v)}
    {f' : ℕ → Maps (X v) (X u)} {g' : Maps (Y v) (Y u)}
    (h : R.Correspond u v f g) (h' : R.Correspond v u f' g') :
    Lim (fun n => Matrix.trace ((f' n).val * (f n).val)) (Matrix.trace (g'.val * g.val)) := by
  have he := (of_coordinates h').comp (of_coordinates h)
  exact R.trace_limit u (f := fun n => ⟨_,he.mem n⟩) (g := ⟨_,he.mem'⟩)
    (to_coordinates he.parts)

end Bridge
end LeanK6.Tree
