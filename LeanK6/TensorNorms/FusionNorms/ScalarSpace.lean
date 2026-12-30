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
public import LeanK6.TensorNorms.FusionNorms.Quotients
public import LeanK6.TensorNorms.Lifting

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

namespace LeanK6.Statements.Fusion.RepCat
open CategoryTheory CategoryTheory.Limits MonoidalCategory Matrix Module
open LeanK6.IntegralTensors.RegularMeridian
open scoped Kronecker

variable {L H : Type} [Field L] [Ring H] [HopfAlgebra L H]
    {P B X Y : RepCat L H}

def contragredient (P : RepCat L H) : RepCat L H := ⟨P.V,Rep.dual P.ρ⟩

def dualMap (q : P ⟶ B) : contragredient B ⟶ contragredient P :=
  ofMat (mat (X := P) (Y := B) q)ᵀ (Rep.transpose P.ρ B.ρ (maps q))

theorem dual_injective (q : P ⟶ B) (hq : Epi q) :
    Function.Injective (mat (dualMap q)).mulVecLin := by
  intro x y e
  change (mat q)ᵀ *ᵥ x = (mat q)ᵀ *ᵥ y at e
  rw [Matrix.mulVec_transpose,Matrix.mulVec_transpose] at e
  funext i
  obtain ⟨z,hz⟩ := surjective_of_epi q hq (Pi.single i 1)
  rw [Matrix.mulVecLin_apply] at hz
  have h := congrArg (fun w => w ⬝ᵥ z) e
  simp only [← Matrix.dotProduct_mulVec,hz,dotProduct_single_one] at h
  exact h

theorem dual_mono (q : P ⟶ B) (hq : Epi q) : Mono (dualMap q) where
  right_cancellation {Z} f g e := by
    apply vec_ext
    intro z
    apply dual_injective q hq
    change mat (dualMap q) *ᵥ (mat f *ᵥ z) = mat (dualMap q) *ᵥ (mat g *ᵥ z)
    rw [Matrix.mulVec_mulVec, ← mat_comp,e,mat_comp,← Matrix.mulVec_mulVec]

namespace ScalarSpace

open LeanK6.Statements.Lifting

variable (q : P ⟶ B)

abbrev ambient (P : RepCat L H) := P ⊗ contragredient P

def S : Stable (contragredient P) := image (dualMap q)
def PS : Stable (ambient P) := image (P ◁ (S q).ι)

theorem S_space : (S q).space = imageS (mat (X := P) (Y := B) q) := rfl
theorem PS_space : (PS q).space = subPS (mat (X := P) (Y := B) q) := by
  let f : Matrix P.V (S q).obj.V L := mat (Y := contragredient P) (S q).ι
  have e : (PS q).space = subPS fᵀ := by
    rw [subPS_eq, Matrix.transpose_transpose]
    rfl
  have e' : imageS fᵀ = imageS (mat q) := by
    rw [imageS,Matrix.transpose_transpose, ← S_space q]
    exact (S q).inclusion_range
  rw [e]
  ext x
  change (∀ i, (fun j => x (i,j)) ∈ imageS fᵀ) ↔
    (∀ i, (fun j => x (i,j)) ∈ imageS (mat q))
  rw [e']

variable (hs : Function.Involutive (HopfAlgebra.antipode L (A := H)))

def coev (B : RepCat L H) : 𝟙_ (RepCat L H) ⟶ ambient B :=
  ofMat (Rep.up L B.V) (Rep.cupLeft B.ρ hs)

def line : 𝟙_ (RepCat L H) ⟶ B ⊗ contragredient P :=
  coev hs B ≫ (B ◁ dualMap q)

theorem line_eq : mat (line q hs) *ᵥ 1 = coevQ (mat (X := P) (Y := B) q) := by
  rw [line,mat_comp,← Matrix.mulVec_mulVec]
  have e : mat (coev hs B) *ᵥ 1 = coevOne L B.V := by
    funext x
    change ((Rep.up L B.V) *ᵥ (1 : Unit → L)) x = _
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_unique,Pi.one_apply,mul_one]
    rfl
  rw [e]
  rfl

theorem unit_action (a : H) (v : (𝟙_ (RepCat L H)).Vectors) :
    (𝟙_ (RepCat L H)).act a v = Coalgebra.counit (R := L) a • v := by
  change Rep.unit L H a *ᵥ v = _
  rw [Rep.unit_apply,Matrix.smul_mulVec,Matrix.one_mulVec]

include hs in
theorem line_action (a : H) :
    (B ⊗ contragredient P).act a (coevQ (mat (X := P) (Y := B) q)) =
      Coalgebra.counit (R := L) a • coevQ (mat (X := P) (Y := B) q) := by
  rw [← line_eq q hs,mat_natural,unit_action,Matrix.mulVec_smul]

def project : ambient P ⟶ B ⊗ contragredient P := q ▷ contragredient P

include hs in
theorem scalar_action (a : H) (x : (ambient P).Vectors) (c : L)
    (hx : mat (project q) *ᵥ x = c • coevQ (mat (X := P) (Y := B) q)) :
    mat (project q) *ᵥ (ambient P).act a x =
      (Coalgebra.counit (R := L) a * c) • coevQ (mat (X := P) (Y := B) q) := by
  rw [← mat_natural, hx, map_smul, line_action q hs, smul_smul, mul_comm]

def T : Stable (ambient P) where
  space := subT (mat (X := P) (Y := B) q)
  closed := by
    intro a x hx
    obtain ⟨hPS,c,hc⟩ := hx
    rw [← PS_space q] at hPS
    exact ⟨PS_space q ▸ (PS q).closed a x hPS,_,scalar_action q hs a x c hc⟩

variable (hB : ¬ IsZero B) (hq : Epi q)

include hB hq in
theorem line_nonzero : coevQ (mat q) ≠ 0 := by
  intro e
  obtain ⟨i⟩ := (nonzero_iff B).mp hB
  have hm : mat (dualMap q) = 0 := by
    ext j k
    exact (coevQ_apply _ (k,j)).symm.trans (congrFun e (k,j))
  have h : (Pi.single i 1 : B.V → L) = 0 :=
    dual_injective q hq (by rw [hm,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,
      Matrix.zero_mulVec,Matrix.zero_mulVec])
  exact one_ne_zero (by simpa only [Pi.single_eq_same,Pi.zero_apply] using congrFun h i)

def coefficient : (T q hs).space →ₗ[L] L :=
  letI : Nonempty B.V := (nonzero_iff B).mp hB
  ell (surjective_of_epi q hq)

theorem coefficient_spec (x : (T q hs).space) :
    mat (project q) *ᵥ x.val = coefficient q hs hB hq x • coevQ (mat (X := P) (Y := B) q) :=
  x.property.2.choose_spec

theorem coefficient_action (a : H) (x : (T q hs).space) :
    coefficient q hs hB hq ((T q hs).restriction a x) =
      Coalgebra.counit (R := L) a * coefficient q hs hB hq x := by
  apply smul_left_injective L (line_nonzero q hB hq)
  exact (coefficient_spec q hs hB hq ((T q hs).restriction a x)).symm.trans
    (scalar_action q hs a _ _ (coefficient_spec q hs hB hq x))

def ℓ : (T q hs).obj ⟶ 𝟙_ (RepCat L H) :=
  ofLinear (LinearMap.pi fun _ : Unit => (coefficient q hs hB hq).comp
    (T q hs).basis.symm.toLinearMap) (by
      intro a x
      rw [unit_action]
      funext u
      change _ * coefficient q hs hB hq ((T q hs).basis.symm x) =
        coefficient q hs hB hq ((coord (T q hs).restriction).symm
          ((present (T q hs).restriction).act a x))
      rw [coord_symm_act]
      exact (coefficient_action q hs hB hq a _).symm)

theorem ℓ_apply (x : (T q hs).obj.Vectors) :
    (mat (ℓ q hs hB hq) *ᵥ x) () = coefficient q hs hB hq ((T q hs).basis.symm x) := by
  rw [ℓ,ofLinear_apply]
  rfl

theorem condition :
    (T q hs).ι ≫ project q = ℓ q hs hB hq ≫ line q hs := by
  apply vec_ext
  intro x
  rw [mat_comp,mat_comp,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Stable.inclusion,
    coefficient_spec q hs hB hq]
  have e : mat (ℓ q hs hB hq) *ᵥ x =
      coefficient q hs hB hq ((T q hs).basis.symm x) • (1 : Unit → L) := by
    funext j
    simp only [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    exact ℓ_apply q hs hB hq x
  rw [e,Matrix.mulVec_smul,line_eq]

def intoPS : (T q hs).obj ⟶ (PS q).obj :=
  (PS q).induced (T q hs).ι fun x => by
    rw [Stable.inclusion,PS_space]
    exact ((T q hs).basis.symm x).property.1

theorem intoPS_ι : intoPS q hs ≫ (PS q).ι = (T q hs).ι :=
  (PS q).induced_ι _ _

theorem condition_apply (x : (T q hs).obj.Vectors) :
    mat (project q) *ᵥ (mat (T q hs).ι *ᵥ x) =
      (mat (ℓ q hs hB hq) *ᵥ x) () • coevQ (mat q) := by
  have e := congrArg (fun f => mat f *ᵥ x) (condition q hs hB hq)
  simp only [mat_comp, ← Matrix.mulVec_mulVec] at e
  refine e.trans ?_
  rw [← line_eq q hs,← Matrix.mulVec_smul]
  congr 1
  funext u
  exact (mul_one _).symm

theorem factor_iff {Y : RepCat L H}
    (t : Y ⟶ ambient P) (l : Y ⟶ 𝟙_ (RepCat L H)) :
    (∃ u : Y ⟶ (T q hs).obj, u ≫ (T q hs).ι = t ∧ u ≫ ℓ q hs hB hq = l) ↔
      ∀ y, ∃ ht : mat t *ᵥ y ∈ (T q hs).space,
        (mat l *ᵥ y) () = coefficient q hs hB hq ⟨_,ht⟩ := by
  constructor
  · rintro ⟨u,rfl,rfl⟩ y
    rw [mat_comp,mat_comp,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    have c := condition_apply q hs hB hq (mat u *ᵥ y)
    have m : mat (T q hs).ι *ᵥ (mat u *ᵥ y) ∈ subPS (mat (X := P) (Y := B) q) := by
      rw [← PS_space q,← intoPS_ι q hs,mat_comp,← Matrix.mulVec_mulVec,Stable.inclusion]
      exact Subtype.property _
    let : Nonempty B.V := (nonzero_iff B).mp hB
    refine ⟨⟨m,_,c⟩,?_⟩
    exact (ell_eq (surjective_of_epi q hq)
      ⟨mat (T q hs).ι *ᵥ (mat u *ᵥ y),⟨m,_,c⟩⟩ c).symm
  intro h
  have ht : ∀ y, mat t *ᵥ y ∈ (T q hs).space := fun y => (h y).choose
  refine ⟨(T q hs).induced t ht,(T q hs).induced_ι _ _,?_⟩
  apply vec_ext
  intro y
  rw [mat_comp,← Matrix.mulVec_mulVec, Stable.induced_apply]
  funext i
  change (mat (ℓ q hs hB hq) *ᵥ _) () = _
  rw [ℓ_apply,LinearEquiv.symm_apply_apply]
  exact (h y).choose_spec.symm

end ScalarSpace

end LeanK6.Statements.Fusion.RepCat
end
