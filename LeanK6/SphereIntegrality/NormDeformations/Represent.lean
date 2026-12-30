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

public import LeanK6.SphereIntegrality.IntegralModels.Integral
public import LeanK6.SphereIntegrality.IntegralModels.LiftTorsion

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

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {n : ℕ}

abbrev Sq (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R
abbrev IsoMat (n : ℕ) (R : Type*) [CommRing R] := (Sq n R)ˣ

namespace Detector
variable {k R : Type} [NormedField k] [CommRing R] [Algebra k R] (E : Detector k R)

def sample (i : ℕ) : Sq n ↥(E.bounded (atTop : Filter ℕ)) →+* Sq n R :=
  (E.atIndex atTop i).toRingHom.mapMatrix

def project : Sq n ↥(E.bounded (atTop : Filter ℕ)) →+* Sq n (E.RingAt (atTop : Filter ℕ)) :=
  (E.cls atTop).toRingHom.mapMatrix

def evaluate : Sq n (E.RingAt (atTop : Filter ℕ)) →+* Sq n k :=
  (E.aug atTop).toRingHom.mapMatrix

def constant (n : ℕ) : Sq n k →+* Sq n ↥(E.bounded (atTop : Filter ℕ)) :=
  (algebraMap k _).mapMatrix

theorem evaluate_constant (M : Sq n k) :
    E.evaluate (E.project (E.constant n M)) = M := by
  apply Matrix.ext
  intro j l
  exact (E.first (atTop : Filter ℕ)).commutes (M j l)

theorem sample_constant (M : Sq n k) (i : ℕ) :
    E.sample i (E.constant n M) = M.map (algebraMap k R) := by
  apply Matrix.ext
  intro j l
  exact (E.atIndex atTop i).commutes (M j l)

variable {G : Type} [Group G]

theorem realize (A : G →* Sq n k) (T : G →* Sq n (E.RingAt (atTop : Filter ℕ)))
    (e : ∀ g, E.evaluate (T g) = A g)
    (V : G → Sq n (↥(E.bounded (atTop : Filter ℕ)))) (h : ∀ g, E.project (V g) = T g) :
    ∃ F : Approximation E (atTop : Filter ℕ) A ∅, ∀ g i, F.Y g i = E.sample i (V g) := by
  have first (g) : (V g).map (E.first atTop) = A g := by
    rw [← e,← h]
    rfl
  have one : (V 1).map (E.cls atTop) = Matrix.map 1 (E.cls atTop) := by
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    exact (h 1).trans (map_one T)
  have mul (g k) : (V (g*k)).map (E.cls atTop) = (V g * V k).map (E.cls atTop) := by
    change E.project _ = E.project _
    rw [map_mul,h,h,h,map_mul]
  refine ⟨{ Y := fun g i => E.sample i (V g)
            eval := ?_
            bd := fun g j k => (V g j k).property.2
            one := ?_
            mul := ?_
            power := fun _ hx => hx.elim },fun _ _ => rfl⟩
  · intro g j k
    rw [← first]
    exact (V g j k).property.1
  · intro j k
    have t := E.vanishes _ _ _ one j k
    simp only [Matrix.map_one _ (map_zero _) (map_one _)] at t
    exact t
  · intro g k j l
    have t := E.vanishes _ _ _ (mul g k) j l
    simp only [Matrix.map_mul] at t
    exact t

end Detector

namespace Tilt
abbrev D (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] := Series.detector K
abbrev Family (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] :=
  ↥((D K).bounded (atTop : Filter ℕ))
abbrev Coeff (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] :=
  (D K).RingAt (atTop : Filter ℕ)

def take (i : ℕ) : Sq n (Family K) →+* Sq n (Series K) := (D K).sample i

def reduce : Sq n (Family K) →+* Sq n (Coeff K) := (D K).project

def eval : Sq n (Coeff K) →+* Sq n K := (D K).evaluate

def const (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (n : ℕ) :
    Sq n K →+* Sq n (Family K) := (D K).constant n

def embed (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (n : ℕ) :
    Sq n K →+* Sq n (Coeff K) := reduce.comp (const K n)

theorem eval_embed (M : Sq n K) : eval (embed K n M) = M := (D K).evaluate_constant M

theorem reduce_const (M : Sq n K) : reduce (const K n M) = embed K n M := rfl

theorem take_const (M : Sq n K) (i : ℕ) : take i (const K n M) = M.map (algebraMap K (Series K)) :=
  (D K).sample_constant M i

def Control (θ : ℕ → ℝ) (p q : Fin n → ℝ) (Z : Sq n (Coeff K)) : Prop :=
  ∃ (Y : Sq n (Family K)), reduce Y = Z ∧ ∃ C : ℝ, ∀ᶠ i in atTop,
    MatrixWeight p q (θ i * C) (take i Y)

namespace Control
variable {θ : ℕ → ℝ} {p q r : Fin n → ℝ} {A B : Sq n (Coeff K)}

theorem mul (a : Control θ p q A) (b : Control θ q r B) : Control θ p r (A*B) := by
  obtain ⟨Y,e,C,h⟩ := a
  obtain ⟨Z,f,D,h'⟩ := b
  refine ⟨Y*Z,by rw [map_mul,e,f],C+D,?_⟩
  filter_upwards [h,h'] with i hi hj
  rw [map_mul,mul_add]
  exact hi.mul hj

theorem constant (A : Sq n K) (h : ∀ j k, ‖A j k‖ ≤ Real.exp (q k - p j)) :
    Control θ p q (embed K n A) := by
  refine ⟨const K n A,reduce_const A,0,Eventually.of_forall fun i => ?_⟩
  rw [take_const,mul_zero]
  intro j k
  rw [Matrix.map_apply,AddMonoidAlgebra.coe_algebraMap,Function.comp_apply,add_zero]
  exact Weight.single (d := 0) (v := A j k) (by rw [sub_zero]; exact h j k)

end Control

variable {G : Type} [Group G]

theorem hasTilts (A : G →* Sq n K) (T : G →* Sq n (Coeff K))
    (e : ∀ g, eval (T g) = A g)
    {θ : ℕ → ℝ} (hθ : Tendsto θ atTop (𝓝 0)) (p : Fin n → ℝ) (B : IsoMat n K)
    (bound : ∀ g, Control θ p p (embed K n B.val * T g * embed K n (B⁻¹).val)) :
    HasTilts A ∅ := by
  choose W hW hw using bound
  choose C hC using hw
  let L := const K n (B⁻¹).val
  let R := const K n B.val
  let V (g : G) := L * W g * R
  have be : embed K n (B⁻¹).val * embed K n B.val = 1 := by
    rw [← map_mul,Units.inv_mul,map_one]
  have eq (g) : reduce (V g) = T g := by
    unfold V L R
    rw [map_mul,map_mul,hW,reduce_const,reduce_const,← mul_assoc,← mul_assoc,be,
      one_mul,mul_assoc,be,mul_one]
  obtain ⟨F,hF⟩ := (D K).realize A T e V eq
  refine ⟨F,θ,hθ,fun g => ⟨C g,?_⟩⟩
  have rl : R * L = 1 := by unfold R L; rw [← map_mul,Units.mul_inv,map_one]
  filter_upwards [hC g] with i hi
  change Weight _ (F.Y g i).trace
  have ht : F.Y g i = take i (V g) := hF g i
  rw [ht]
  unfold V
  rw [map_mul,map_mul,Matrix.trace_mul_cycle,← map_mul,rl,map_one,one_mul]
  exact hi.trace

end Tilt
end SphereIntegrality
end
