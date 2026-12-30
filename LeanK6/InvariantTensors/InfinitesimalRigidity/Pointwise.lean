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

public import LeanK6.InvariantTensors.InfinitesimalRigidity.Layer
public import LeanK6.InvariantTensors.Contractions.GaugeProduct

/-!
# Linearizing families of tensor isomorphisms
-/
@[expose] public section
noncomputable section
namespace LeanK6.Rigidity
open Matrix LeanK6.IntegralTensors.Orbit

variable {I L k T A : Type*} [Field k] [DecidableEq I] [Fintype I] (n : L → ℕ)
    (x : GaugeIndex n → T → k)

def mats (g : GaugeIndex n → A) (b : Bool) : Blocks n A :=
  fun l => Matrix.of fun i j => g ⟨l,b,i,j⟩

def familyMat (b : Bool) : Blocks n (Family.ring x) :=
  mats n (Family.coord x) b

def specialize (y : T) (b : Bool) : Blocks n k :=
  mats n (fun i => x i y) b

def logarithm (y : T) (D : Family.ring x →ₗ[k] k) : Blocks n k :=
  fun l => (familyMat n x true l).map D * specialize n x y false l

theorem eq_family {U V : Type*} (M N : Matrix U V (Family.ring x))
    (h : ∀ y, M.map (Family.atPoint x y).toRingHom =
      N.map (Family.atPoint x y).toRingHom) : M = N :=
  Matrix.ext fun i j => Family.ext x fun y => congrArg (fun Q => Q i j) (h y)

theorem family_inverse (h : ∀ y, IsGauge n fun i => x i y) (b : Bool) (l : L) :
    familyMat n x b l * familyMat n x (!b) l = 1 := by
  apply eq_family n x
  intro y
  rw [image_mul,image_identity]
  exact h y l b

theorem family_identity (u v u' v' : I → L)
    (S : Matrix (Branch n u' v') (Branch n u v) k)
    (h : ∀ y, action n u' v' (specialize n x y true) * S =
      S * action n u v (specialize n x y true)) :
    action n u' v' (familyMat n x true) * S.map (algebraMap k (Family.ring x)) =
      S.map (algebraMap k (Family.ring x)) * action n u v (familyMat n x true) := by
  apply eq_family n x
  intro y
  rw [image_mul,image_mul,image_action,image_action]
  have hs : (S.map (algebraMap k (Family.ring x))).map (Family.atPoint x y).toRingHom = S :=
    image_constant (Family.atPoint x y) S
  rw [hs]
  exact h y

theorem inverse_intertwine {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {R R' : Matrix V V k} {L L' : Matrix U U k}
    {M : Matrix V U k} (hR : R' * R = 1) (hL : L * L' = 1)
    (he : R * M = M * L) :
    R' * M = M * L' := by
  calc
    R' * M = R' * ((M * L) * L') := by rw [Matrix.mul_assoc M,hL,Matrix.mul_one]
    _ = M * L' := by rw [← he,← Matrix.mul_assoc,← Matrix.mul_assoc,hR,Matrix.one_mul]

theorem logarithmic_identity (hg : ∀ y, IsGauge n fun i => x i y)
    (u v u' v' : I → L)
    (S : Matrix (Branch n u' v') (Branch n u v) k)
    (h : ∀ y, action n u' v' (specialize n x y true) * S =
      S * action n u v (specialize n x y true))
    (y : T) (D : Family.ring x →ₗ[k] k) (hd : DerivationRules (Family.atPoint x y) D) :
    variation n u' v' (logarithm n x y D) * S = S * variation n u v (logarithm n x y D) := by
  have hi : action n u' v' (specialize n x y false) * S =
      S * action n u v (specialize n x y false) :=
    inverse_intertwine
      (action_inverse n u' v' _ (specialize n x y true) (fun i => hg y i false))
      (action_inverse n u v (specialize n x y true) _ (fun i => hg y i true)) (h y)
  exact infinitesimal_intertwining n u v u' v' hd (familyMat n x true)
    (specialize n x y false) (fun i => hg y i true) S (family_identity n x u v u' v' S h) hi

theorem log_scalar (hg : ∀ y, IsGauge n fun i => x i y)
    (y : T) (D : Family.ring x →ₗ[k] k) (hd : DerivationRules (Family.atPoint x y) D)
    (l : L) (z : k) (hz : logarithm n x y D l = z • 1) (b : Bool) :
    (familyMat n x b l).map D = (if b then z else -z) • specialize n x y b l := by
  have hf : (familyMat n x true l).map D = z • specialize n x y true l := by
    have he := congrArg (fun M => M * specialize n x y true l) hz
    change (familyMat n x true l).map D * specialize n x y false l *
      specialize n x y true l = (z • 1) * specialize n x y true l at he
    rw [Matrix.mul_assoc,show specialize n x y false l * specialize n x y true l = 1
      from hg y l false,Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul] at he
    exact he
  cases b
  · exact hd.inverse (familyMat n x true l) (familyMat n x false l)
      (family_inverse n x hg false l) (hg y l true) (hg y l false) z hf
  · exact hf

end LeanK6.Rigidity
