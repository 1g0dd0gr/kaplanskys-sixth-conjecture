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
public import LeanK6.SphereIntegrality.NormDeformations.Measure

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Matrix Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5700
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {n : ℕ}
    {p q : Fin n → ℝ} {a : ℝ} {U V : ℕ → Sq n (Series K)} {Z W : Sq n (Coeff K)}

structure Presents (U : ℕ → Sq n (Series K)) (Z : Sq n (Coeff K)) : Prop where
  base : ∀ i, value K n (U i) = eval Z
  rep : ∃ Y : Sq n (Family K), reduce Y = Z ∧ ∀ i, take i Y = U i

theorem present (h : ∀ i, Cap p q a (U i)) {A : Sq n K} (v : ∀ i, value K n (U i) = A) :
    ∃ Z, Presents U Z := by
  have l (j k : Fin n) : Tendsto (fun i => (D K).ev (U i j k)) atTop (𝓝 (A j k)) := by
    have e (i) : (D K).ev (U i j k) = A j k :=
      congrArg (fun M : Sq n K => M j k) (v i)
    simp only [e]
    exact tendsto_const_nhds
  let Y : Sq n (Family K) := Matrix.of fun j k =>
    ⟨(A j k,fun i => U i j k),l j k,Real.exp (q k-p j+a),Eventually.of_forall (fun i => h i j k)⟩
  exact ⟨reduce Y,fun i => v i,Y,rfl,fun _ => rfl⟩

namespace Presents

theorem constant (A : Sq n K) : Presents (fun _ => put K n A) (embed K n A) :=
  ⟨fun _ => (value_put A).trans (eval_embed A).symm,
    const K n A,rfl,take_const A⟩

theorem one : Presents (fun _ : ℕ => (1 : Sq n (Series K))) 1 := by
  simpa only [map_one] using constant (1 : Sq n K)

theorem mul (u : Presents U Z) (v : Presents V W) :
    Presents (fun i => U i * V i) (Z * W) := by
  obtain ⟨Y,hY,e⟩ := u.rep
  obtain ⟨Y',hY',e'⟩ := v.rep
  exact ⟨fun i => by rw [map_mul,u.base,v.base,map_mul],
    Y*Y',by rw [map_mul,hY,hY'],fun i => by rw [map_mul,e,e']⟩

theorem congr (u : Presents U Z) (e : ∀ i, U i = V i) : Presents V Z :=
  funext e ▸ u

theorem eq_limit (u : Presents U Z) (v : Presents V W) (e : eval Z = eval W)
    (h : ∀ j k, Tendsto (fun i => Series.size (U i j k - V i j k)) atTop (𝓝 0)) : Z = W := by
  obtain ⟨Y,rfl,b⟩ := u.rep
  obtain ⟨Y',rfl,b'⟩ := v.rep
  apply Approximation.eq_cls (D := D K) (l := (atTop : Filter ℕ)) Y Y' e
  intro j k
  change Tendsto (fun i => Series.size (take i Y j k - take i Y' j k)) _ _
  simp only [b,b']
  exact h j k

theorem unique (u : Presents U Z) (v : Presents U W) : Z = W := by
  apply u.eq_limit v ((u.base 0).symm.trans (v.base 0))
  intro j k
  simp only [sub_self,Series.size_zero]
  exact tendsto_const_nhds

theorem eq_close (u : Presents U Z) (v : Presents V W) (e : eval Z = eval W)
    (h : ∀ i, Cap p q (-↑i+a) (U i - V i)) : Z = W := by
  apply u.eq_limit v e
  intro j k
  apply squeeze_zero (fun _ => Series.size_nonneg _) (fun i => h i j k)
  have t : Tendsto (fun i : ℕ => -(i:ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  exact Real.tendsto_exp_atBot.comp (tendsto_const_nhds.add_atBot (t.atBot_add tendsto_const_nhds))

theorem control (u : Presents U Z) {θ : ℕ → ℝ} (h : ∀ i, MatrixWeight p q (θ i*a) (U i)) :
    Control θ p q Z := by
  obtain ⟨Y,e,b⟩ := u.rep
  exact ⟨Y,e,a,Eventually.of_forall fun i => by rw [b]; exact h i⟩

end Presents
end Tilt
end SphereIntegrality
end
