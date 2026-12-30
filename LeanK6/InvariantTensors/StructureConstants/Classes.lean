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

public import LeanK6.InvariantTensors.OrbitClosure.Gauge
public import LeanK6.InvariantTensors.InfinitesimalRigidity.Identity
public import LeanK6.InvariantTensors.Contractions.Gauge

/-! # The stabilizer of a trivalent tuple up to simple scalars (§5.4) -/
@[expose] public section
noncomputable section
namespace LeanK6.Rigidity.Rules
open LeanK6.IntegralTensors LeanK6.IntegralTensors.Orbit LeanK6.Closure

variable {S J k : Type} [Fintype S] [DecidableEq S] [Field k] (F : Rules S)

theorem scale_quot (z w : S → kˣ) (g : GaugeIndex F.n → k) :
    F.scale (z / w) (F.scale w g) = F.scale z g := by
  have h (l : Label S) : ratio (z / w) l = ratio z l / ratio w l := by
    simp [ratio,div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm]
  funext ⟨l,b,i,j⟩
  cases b
  · rw [scale_backward,scale_backward,scale_backward,h,← mul_assoc,← Units.val_mul,
      inv_div,div_eq_mul_inv]
    simp [mul_assoc,mul_comm,mul_left_comm]
  · rw [scale_forward,scale_forward,scale_forward,h,← mul_assoc,← Units.val_mul,div_mul_cancel]

/-- The kernel on the trivalent spaces is finite. The bounded-order
argument uses only the finiteness of the simples and the existence of a
simple in each binary tensor product. -/
theorem finite_scalar_fibre (g : GaugeIndex F.n → k) :
    Finite {z : S → kˣ // F.scalar z = g} := by
  let R (a b c : S) := 0 < F.n (a,b,c)
  let T := {z : S → kˣ // F.scalar z = g}
  rcases isEmpty_or_nonempty T with h|hw
  · infer_instance
  obtain ⟨z⟩ := hw
  letI := ScalarKernel.finite_fibre R F.has_output (ScalarKernel.action R z.val)
  have he (w : T) : ScalarKernel.action R w.val = ScalarKernel.action R z.val := by
    funext a b c h
    let i : Fin (F.n (a,b,c)) := ⟨0,h⟩
    have h' := congrFun (w.property.trans z.property.symm) ⟨(a,b,c),true,i,i⟩
    apply Units.ext
    simpa only [scalar,ite_true,Matrix.one_apply_eq,mul_one,ScalarKernel.action,ratio] using h'
  apply Finite.of_injective (β := {w : S → kˣ // ScalarKernel.action R w =
      ScalarKernel.action R z.val}) (fun w : T => ⟨w.val,he w⟩)
  intro a b h
  exact Subtype.ext (congrArg (fun a : {w : S → kˣ // ScalarKernel.action R w = ScalarKernel.action R z.val} => a.val) h)

variable (s t : J → List (Label S)) (x y : Coefficient F.n s t → k)

/-- Choose a representative of each tensor isomorphism class occurring among the
structures. The residual scalar transformation then fixes the marked tuple. -/
theorem marked_classes [CharZero k] [IsAlgClosed k]
    (M : F.Associator k) (hm : F.LeftInverse M) (ha : F.Averaging M)
    (hfix : ∀ g, IsGauge F.n g → transformed F.n s t y g = y → F.TensorStructure M g)
    (hs : ∀ z : S → kˣ, transformed F.n s t y (F.scalar z) = y →
      transformed F.n s t x (F.scalar z) = x) :
    (relative F.n s t x y).Finite := by
  obtain ⟨T,hT,r,hr,h⟩ := F.tensor_classes M hm ha
  let U := {i : T // ∃ w, transformed F.n s t y (F.scale w (r i)) = y}
  let w (i : U) := Classical.choose i.property
  let rep (i : U) := F.scale (w i) (r i.val)
  have ho (i : U) : IsGauge F.n (rep i) := compose_ok _ (hr _).1 (F.scalar_ok _)
  have hf (i : U) : transformed F.n s t y (rep i) = y := Classical.choose_spec i.property
  apply finite_of_classes _ _ _ _ _ rep
  intro g hg hy
  obtain ⟨i,z,he⟩ := h g (hfix g hg hy)
  let j : U := ⟨i,z,he ▸ hy⟩
  let u := z / w j
  have he' : g = F.scale u (rep j) := he.trans (F.scale_quot z (w j) (r i)).symm
  refine ⟨j,F.scalar u,F.scalar_ok _,hs u ?_,he'⟩
  have hfix' := congrArg (fun a => transformed F.n s t a (flip F.n (rep j)))
    (hy.trans (hf j).symm)
  rw [he',scale,← transformed_compose] at hfix'
  exact (cancel _ _ _ _ (ho j)).symm.trans (hfix'.trans (cancel _ _ _ _ (ho j)))

end LeanK6.Rigidity.Rules
