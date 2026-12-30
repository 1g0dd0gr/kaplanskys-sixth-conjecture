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

public import LeanK6.InvariantTensors.Contractions.Elementary

/-! # The mixed tensor formula over a commutative ring -/
@[expose] public section
noncomputable section
namespace LeanK6.IntegralTensors.Orbit.Split
open MvPolynomial

variable {I J : Type*} (d : I → ℕ) (s t : J → List I)
    {R S E : Type*} [CommRing R] [CommRing S] [Field E]

def mixed (a : Coefficient d s t → R) (g : GaugeIndex d → R)
    (x : Coefficient d s t) : R :=
  let j := x.1
  ∑ u : WordIndex d (t j), ∑ v : WordIndex d (s j),
    (∏ i, g ⟨(t j).get i,true,x.2.1 i,u i⟩) *
    a ⟨j,u,v⟩ *
    (∏ i, g ⟨(s j).get i,false,v i,x.2.2 i⟩)

theorem mixed_map (φ : R →+* S) (a : Coefficient d s t → R) (g : GaugeIndex d → R) :
    φ ∘ mixed d s t a g = mixed d s t (φ ∘ a) (φ ∘ g) := by
  funext x
  simp only [mixed,Function.comp_apply,map_sum,map_mul,map_prod]

theorem mixed_field (φ : R →+* E) (a : Coefficient d s t → R) (g : GaugeIndex d → R) :
    φ ∘ mixed d s t a g = transformed d s t (φ ∘ a) (φ ∘ g) :=
  mixed_map d s t φ a g

theorem eval_comp {σ : Type*} (φ : S →+* E) (r : R →+* S) (a : σ → S)
    (P : MvPolynomial σ R) :
    φ (eval₂Hom r a P) = eval₂Hom (φ.comp r) (φ ∘ a) P := by
  induction P using MvPolynomial.induction_on with
  | C x => rw [eval₂Hom_C,eval₂Hom_C,RingHom.comp_apply]
  | add P Q hP hQ => rw [map_add,map_add,map_add,hP,hQ]
  | mul_X P i hP => rw [map_mul,map_mul,map_mul,hP,eval₂Hom_X',eval₂Hom_X']; rfl

end LeanK6.IntegralTensors.Orbit.Split
