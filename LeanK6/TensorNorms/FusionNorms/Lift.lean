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

public import LeanK6.TensorNorms.FusionNorms.Isometries
public import LeanK6.TensorNorms.FusionNorms.LiftObject
public import LeanK6.TensorNorms.FusionNorms.Lifting
public import LeanK6.TensorNorms.Lifting

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Lemma 6.2 for a braided fusion category K

The setting is that of
`LeanK6/TensorNorms/FusionNorms/General.lean`.
-/
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 140000

namespace LeanK6.Statements.Fusion
open CategoryTheory MonoidalCategory Matrix Module Limits
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.Ultra LeanK6.Orthogonal
open LeanK6.Flag.TensorSlots LeanK6.Exhaust
open scoped Kronecker
attribute [local implicit_reducible] LeanK6.Power.Half.Double.Letter.tensor
  LeanK6.Power.Half.Double.Letter.empty LeanK6.Flag.TensorSlots.State.contra
  LeanK6.Flag.TensorSlots.State.sumWord

universe v u

variable {p : ℕ} [Fact p.Prime] {H : Type} [Ring H] [HopfAlgebra (Local p) H]
  {𝒦 : Type u} [Category.{v} 𝒦] [Preadditive 𝒦] [Linear (Local p) 𝒦] {S : Type} [Fintype S]
  [MonoidalCategory 𝒦] [HasFiniteBiproducts 𝒦] {T : Simples (Local p) 𝒦 S} {D : TwoSided 𝒦}
  {F : 𝒦 ⥤ Center (RepCat (Local p) H)}

section Extend
variable [BraidedCategory 𝒦] [F.Braided] [F.Faithful]
  [(F ⋙ Center.forget (RepCat (Local p) H)).Additive]
  [(F ⋙ Center.forget (RepCat (Local p) H)).Linear (Local p)]
  {ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t}
  {U V : LeanK6.Power.Half.Double.Letter.{0} t (read b)} {c₀ : ℝ} {Q : WordNorms T D F c₀}
  (E : ForgottenNorms Q)
local notation "𝓘" => Model.interpret T D F

variable (b hb) in
/-- The norms of (6.1) in coordinates. -/
def ForgottenNorms.extend : Fus.Forgotten b hb (T.letters b hb F) where
  gauge u v := E.s (𝓘 u).word (𝓘 v).word ∘ toC (𝓘 u).e (𝓘 v).e
  norm u v := (E.norm _ _).pullback (toC (𝓘 u).e (𝓘 v).e).toLinearMap (toC (𝓘 u).e (𝓘 v).e).injective
  C := E.c
  nonneg := E.nonneg
  gap u v e he := by
    let i := toC (𝓘 u).e (𝓘 v).e
    let j := toC (𝓘 v).e (𝓘 u).e
    have : Module.Finite (Local p) (objC T D F (𝓘 u).word ⟶ objC T D F (𝓘 v).word) :=
      Module.Finite.equiv i
    refine gap_transport (E.norm _ _) (fun x r h => local_spherical p x r h) (ν_surjective p)
      i.symm j.symm e (E.gap _ _ _ fun g f => ?_)
    refine (he (j.symm g) (i.symm f)).trans ?_
    rw [← toC_trace (𝓘 u).e (𝓘 v).e]
    exact congrArg₂ (fun f g => Matrix.trace (RepCat.mat (f ≫ g))) (i.apply_symm_apply f)
      (j.apply_symm_apply g)
  comp u v w g f := by
    refine (E.comp _ _ _ (toC (𝓘 u).e (𝓘 v).e f) (toC (𝓘 v).e (𝓘 w).e g)).trans_eq ?_
    exact congrArg (E.s _ _) (toC_comp _ _ _ f g).symm
  tensor u v w z f h := by
    refine Eq.trans (congrArg (E.s _ _) ?_) (E.tensor (𝓘 u).word (𝓘 v).word (𝓘 w).word (𝓘 z).word
      (toC (𝓘 u).e (𝓘 v).e f) (toC (𝓘 w).e (𝓘 z).e h))
    exact toC_tensor _ _ _ _ f h
  unit := (congrArg (E.s _ _) toC_unit).trans E.unit

section Isometries
omit [F.Faithful] [(F ⋙ Center.forget (RepCat (Local p) H)).Linear (Local p)]

theorem ForgottenNorms.support_of_coordinate (u : Fus.Form b hb (T.letters b hb F) U)
    (v : Fus.Form b hb (T.letters b hb F) V)
    (f : objC T D F (𝓘 u).word ⟶ objC T D F (𝓘 v).word)
    (hf : 0 ≤ E.s (𝓘 u).word (𝓘 v).word f) {m : Matrix V.V U.V (Local p)}
    (he : ((toC (𝓘 u).e (𝓘 v).e).symm f).val = m) :
    (E.extend b hb).Support u v m := by
  subst m
  let i := toC (𝓘 u).e (𝓘 v).e
  refine ⟨(i.symm f).property,?_⟩
  change 0 ≤ E.s _ _ (i (i.symm f))
  rwa [LinearEquiv.apply_symm_apply]

omit [(F ⋙ Center.forget (RepCat (Local p) H)).Additive] in
theorem ForgottenNorms.identity_bound (hQ : Q.Integral) (x : Expression T.obj.Index) :
    0 ≤ E.s x x (𝟙 _) := by
  have hid := (hQ.ident x).trans (E.above x x (𝟙 _))
  rwa [CategoryTheory.Functor.map_id] at hid

theorem ForgottenNorms.extend_inc (hQ : Q.Integral)
    {n} {A : Fin n → LeanK6.Power.Half.Double.Letter.{0} t (read b)}
    (u : ∀ i, Fus.Form b hb (T.letters b hb F) (A i)) (i : Fin n) :
    (E.extend b hb).Support (u i) (.sum u) (insertCell A i) := by
  let x := fun j => (𝓘 (u j)).word
  have h := E.identity_bound hQ (.sum x)
  rw [(E.minimum hQ x).source] at h
  have hi := h.trans (Finset.inf_le (Finset.mem_univ i))
  rw [Category.comp_id] at hi
  exact E.support_of_coordinate (u i) (.sum u) _ hi
    ((toC_symm_map _ _ _).trans (val_ι (fun j => (𝓘 (u j)).e) i))

theorem ForgottenNorms.extend_proj (hQ : Q.Integral)
    {n} {A : Fin n → LeanK6.Power.Half.Double.Letter.{0} t (read b)}
    (u : ∀ i, Fus.Form b hb (T.letters b hb F) (A i)) (i : Fin n) :
    (E.extend b hb).Support (.sum u) (u i) (removeCell A i) := by
  let x := fun j => (𝓘 (u j)).word
  have h := E.identity_bound hQ (.sum x)
  rw [(E.minimum hQ x).target] at h
  have hi := h.trans (Finset.inf_le (Finset.mem_univ i))
  rw [Category.id_comp] at hi
  exact E.support_of_coordinate (.sum u) (u i) _ hi
    ((toC_symm_map _ _ _).trans (val_π (fun j => (𝓘 (u j)).e) i))

theorem ForgottenNorms.extend_braid (hQ : Q.Integral)
    (u : Fus.Form b hb (T.letters b hb F) U) (v : Fus.Form b hb (T.letters b hb F) V) :
    (E.extend b hb).Support (u.tensor v) (v.tensor u) (cross U.A V.R) := by
  let x := (𝓘 u).word
  let y := (𝓘 v).word
  have he := E.braid_isometry hQ (x.tensor y) x y (𝟙 _)
  rw [Category.id_comp] at he
  exact E.support_of_coordinate (u.tensor v) (v.tensor u) _
    ((E.identity_bound hQ _).trans_eq he.symm)
    ((toC_symm_map _ _ _).trans (val_braid (𝓘 u).e (𝓘 v).e))

theorem ForgottenNorms.extend_unbraid
    (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))) (hQ : Q.Integral)
    (u : Fus.Form b hb (T.letters b hb F) U) (v : Fus.Form b hb (T.letters b hb F) V) :
    (E.extend b hb).Support (v.tensor u) (u.tensor v)
      (inverseCross U.A V.R (antipode (read b))) := by
  let x := (𝓘 u).word
  let y := (𝓘 v).word
  have he := E.braid_inv_isometry hQ (y.tensor x) x y (𝟙 _)
  rw [Category.id_comp] at he
  exact E.support_of_coordinate (v.tensor u) (u.tensor v) _
    ((E.identity_bound hQ _).trans_eq he.symm)
    ((toC_symm_map _ _ _).trans
      (val_inv _ _ _ (val_braid (𝓘 u).e (𝓘 v).e) (inverse_right _ _ (read_reverse b hb hs))))

theorem ForgottenNorms.extend_cup
    (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))) (hF : D.Spherical F)
    (hQ : Q.Integral) (u : Fus.Form b hb (T.letters b hb F) U) :
    (E.extend b hb).Support .unit ((u.dual hs).tensor u) (Duality.cup (Local p) U.V) := by
  let x := (𝓘 u).word
  have he := E.bend_isometry hQ x x (𝟙 _)
  refine E.support_of_coordinate .unit ((u.dual hs).tensor u) _
    ((E.identity_bound hQ _).trans_eq he.symm)
    ((D.bend_coordinates (𝓘 u).e (𝓘 u).e hs hF (𝟙 _)).trans ?_)
  rw [toC_symm_id,Fus.Central.Wave.bent_eq,Matrix.one_kronecker_one,Matrix.one_mul]

end Isometries

theorem ForgottenNorms.extend_ribbon [DecidableEq S]
    (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
    (hF : D.Spherical F) (hQ : Q.Integral) : (E.extend b hb).Ribbon hs := by
  have h : (Q.central (b := b) (hb := hb)).Controls (E.extend b hb) := by
    intro U V u v f
    obtain ⟨a,rfl⟩ := (homEquiv T D F u v).surjective f
    change Q.r _ _ ((homEquiv T D F u v).symm (homEquiv T D F u v a)) ≤ _
    rw [LinearEquiv.symm_apply_apply]
    exact (E.above _ _ a).trans_eq (congrArg (E.s _ _) (toC_val _ _ a).symm)
  have a := central_ribbon (b := b) (hb := hb) Q hs hF hQ
  exact {
    ident := fun u => h.support (a.ident u)
    inc := fun u i => E.extend_inc hQ u i
    proj := fun u i => E.extend_proj hQ u i
    assoc := fun u v w => ⟨h.support (a.assoc u v w).1,h.support (a.assoc u v w).2⟩
    lunit := fun u => ⟨h.support (a.lunit u).1,h.support (a.lunit u).2⟩
    runit := fun u => ⟨h.support (a.runit u).1,h.support (a.runit u).2⟩
    dunit := ⟨h.support a.dunit.1,h.support a.dunit.2⟩
    reverse := fun u v => ⟨h.support (a.reverse u v).1,h.support (a.reverse u v).2⟩
    pivot := fun u => ⟨h.support (a.pivot u).1,h.support (a.pivot u).2⟩
    braid := fun u v => E.extend_braid hQ u v
    unbraid := fun u v => E.extend_unbraid hs hQ u v
    cup := fun u => E.extend_cup hs hF hQ u
    cap := fun u => h.support (a.cap u)
    cupLeft := fun u => h.support (a.cupLeft u)
    capLeft := fun u => h.support (a.capLeft u) }

omit [F.Faithful] [(F ⋙ Center.forget (RepCat (Local p) H)).Linear (Local p)] in
theorem ForgottenNorms.extend_into (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
    (y : Fus.Form b hb (T.letters b hb F) U) (v : Expression T.obj.Index)
    (f : arrows U.R (Expression.obj hs (T.letters b hb F).obj hb v).R) :
    (E.extend b hb).gauge y (wform b hb T F hs v) f =
      E.s (𝓘 y).word v (toC (𝓘 y).e (coords b hb T D F hs v) f) := by
  have key : ∀ m, 𝓘 (wform b hb T F hs v) = m →
      E.s (𝓘 y).word (𝓘 (wform b hb T F hs v)).word (toC (𝓘 y).e (𝓘 (wform b hb T F hs v)).e f) =
        E.s (𝓘 y).word m.word (toC (𝓘 y).e m.e f) := by rintro _ rfl; rfl
  exact key _ (interpret_wform b hb T D F hs v)
end Extend

section Lifts
open LeanK6.Statements.Lifting
variable [FiniteDimensional (Local p) H]
  {m : ℕ} {d : Fin m → ℕ} [∀ j, NeZero (d j)] {b : Basis (BlockIx d) (Local p) H}
  {hb : Fits b (matrixTable d)} {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {Sm : Type} {Λ : LeanK6.Power.Half.Double.Fus.Labels Sm (LeanK6.Power.Half.Double.Letter.{0} (matrixTable d) (read b))}

omit [FiniteDimensional (Local p) H] in
/-- Lemma 6.2 in coordinates. The columns of t are the maps w_k ∘ q with q ∘ w_k = l_k. -/
theorem lifts_forms [Fus.Dominant b hb Λ] {M : Fus.Forgotten b hb Λ} (R : M.Ribbon hs)
    {P : LeanK6.Power.Half.Double.Letter.{0} (matrixTable d) (read b)} (u : Fus.Form b hb Λ P)
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B] (C : Action (matrixTable d) (Local p) B)
    (q : Matrix B P.V (Local p)) (h : q ∈ arrows P.R C) (hq : Function.Surjective q.mulVecLin)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (Y : LeanK6.Power.Half.Double.Letter.{0} (matrixTable d) (read b)) (y : Fus.Form b hb Λ Y)
      (t : arrows Y.R (LeanK6.Power.Half.Double.Letter.tensor b hb (read_valid b hb) P (State.contra b hb hs P)).R)
      (l : arrows Y.R (LeanK6.Power.Half.Double.Letter.empty b hb (read_valid b hb)).R)
      (w : Y.V → Matrix P.V B (Local p)),
      (∀ k, q * w k = l.val () k • (1 : Matrix B B (Local p))) ∧
      (∀ k x, t.val x k = (w k * q) x.1 x.2) ∧
      M.gauge y .unit l < M.gauge y (u.tensor (u.dual hs)) t + (ε : WithTop ℝ) := by
  obtain ⟨g,hg⟩ : ∃ g : Matrix P.V B (Local p), q * g = 1 := by
    choose g hg using fun j : B => hq (Pi.single j 1)
    refine ⟨Matrix.of fun i j => g j i,?_⟩
    ext i j
    refine (congrFun (hg j) i).trans ?_
    rw [Pi.single_apply,Matrix.one_apply]
  obtain ⟨⟨_,⟨⟨Y,y⟩,rfl⟩⟩,t₀,a,ha,ht,-,hqt,hlt⟩ :=
    R.scalar_lifts C h hg (fun x r h => local_spherical p x r h) (ν_surjective p) u u ε hε
  let e := Fintype.equivFin Y.V
  let t : Matrix (P.V × P.V) Y.V (Local p) := Fus.Forgotten.Samples.pair e fun k => t₀ k * q
  change Fus.Forgotten.Samples.row e a ∈ arrows _ _ at ha
  change t ∈ arrows Y.R (LeanK6.Power.Half.Double.Letter.tensor b hb (read_valid b hb) P (State.contra b hb hs P)).R at ht
  change M.rate y .unit (Fus.Forgotten.Samples.row e a) < M.rate y (u.tensor (u.dual hs)) t + _ at hlt
  rw [M.rate_of _ _ _ ha,M.rate_of _ _ _ ht] at hlt
  exact ⟨Y,y,⟨t,ht⟩,⟨_,ha⟩,fun k => t₀ (e k),fun k => hqt (e k),fun _ _ => rfl,hlt⟩
end Lifts

section Square
variable {L : Type} [Field L] {A B : Type} [Fintype A]

theorem square_vec (M : Matrix B A L) (N : Matrix A B L) (Z : Matrix A A L) :
    ((M ⊗ₖ Nᵀ) *ᵥ fun x => Z x.1 x.2) = fun x => (M * Z * N) x.1 x.2 := by
  funext x
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.mul_apply,
    Matrix.kroneckerMap_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end Square

section Main
open LeanK6.Statements.Lifting

/-- **Lemma 6.2** for a general K. Let P be a word of K and q : F(P) → B ≠ 0 an epimorphism in
C, and let T ⊂ P P^* and ℓ : T → 1 be as in the text (`Lifting.subT`, `Lifting.ell`). For the
norms s of (6.1) and every ε > 0 there are a word Y and a morphism t : F(Y) → F(P P^*) in C with
image contained in T such that s(ℓ ∘ t̄) < s(t) + ε. Here l = ℓ ∘ t̄ and s(t) is computed
in Hom_C(F(Y),F(P P^*)). -/
theorem lemma_6_2 [FiniteDimensional (Local p) H] [IsSemisimpleRing H] [BraidedCategory 𝒦]
    [F.Braided] [(F ⋙ Center.forget (RepCat (Local p) H)).Additive]
    [(F ⋙ Center.forget (RepCat (Local p) H)).Linear (Local p)] (hD : Dominant F)
    (hF : D.Spherical F) {c₀ : ℝ} {Q : WordNorms T D F c₀} (hQ : Q.Integral)
    (E : ForgottenNorms Q) (P : Expression T.obj.Index) {B : RepCat (Local p) H}
    (q : objC T D F P ⟶ B) (hB : ¬ IsZero B) (hq : Epi q)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (y : Expression T.obj.Index) (t : objC T D F y ⟶ objC T D F (P.tensor P.dual)),
    ∃! tbar : objC T D F y ⟶ ScalarLift.object P q,
      tbar ≫ ScalarLift.inclusion P q = t ∧
      E.s y .unit ((tbar ≫ ScalarLift.scalar P q hB hq) ≫ (Functor.LaxMonoidal.ε F).f) <
        E.s y (P.tensor P.dual) t + (ε : WithTop ℝ) := by
  classical
  let : Nonempty B.V := (RepCat.nonzero_iff B).mp hB
  have hsurj := RepCat.surjective_of_epi q hq
  let : F.Faithful := Q.faithful
  obtain ⟨m,d,hd,⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed (Local p) H
  have hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)) :=
    LeanK6.TraceBounds.AntipodeTrace.antipode_involutive
  let b := splitBasis (F := Local p) (d := d) e
  have hb : Fits b (matrixTable d) := split_fits e
  let _ : Fus.Dominant b hb (T.letters b hb F) := dominant_word b hb T F hD
  let c := coords b hb T D F hs P
  let q₀ : Matrix B.V (img b hb F (T.word D P)).V (Local p) := RepCat.mat q
  let q' : Matrix B.V (Expression.obj hs (T.letters b hb F).obj hb P).V (Local p) :=
    q₀ * c.g
  have qc : q' * c.f = q₀ := by
    change q₀ * c.g * c.f = q₀; rw [Matrix.mul_assoc,c.gf]; exact Matrix.mul_one _
  have hq₁ : q' ∈ arrows (Expression.obj hs (T.letters b hb F).obj hb P).R (toAct b hb B.ρ) :=
    arrows.comp ((mem_arrows b hb _ _ _).mpr (RepCat.maps q)) c.hg.1
  have hq₂ : Function.Surjective q'.mulVecLin := by
    intro z
    obtain ⟨x,hx⟩ := hsurj z
    refine ⟨c.f *ᵥ x,?_⟩
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,qc]
    exact hx
  obtain ⟨Y,y,t,l,w,hw,ht,hlt⟩ := lifts_forms (E.extend_ribbon hs hF hQ)
    (wform b hb T F hs P) (toAct b hb B.ρ) q' hq₁ hq₂ ε hε
  let k := (Model.interpret T D F y).e
  let l' : objC T D F (Model.interpret T D F y).word ⟶ 𝟙_ (RepCat (Local p) H) :=
    toC k (isoU (b := b) (hb := hb) (F := F)) l ≫ (Functor.OplaxMonoidal.η F).f
  have hl : RepCat.mat l' = l.val * k.f := by
    let l₀ : Matrix Unit Y.V (Local p) := l.val
    change etaM b hb F * (epsM b hb F * l₀ * k.f) = l₀ * k.f
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,eta_eps]
    exact congrArg (· * k.f) (Matrix.one_mul _)
  let Y' := (Model.interpret T D F y).word
  let τ := toC k (coords b hb T D F hs (P.tensor P.dual)) t
  refine ⟨Y',τ,?_⟩
  suffices h : (∃ tbar : objC T D F Y' ⟶ ScalarLift.object P q,
        tbar ≫ ScalarLift.inclusion P q = τ ∧ tbar ≫ ScalarLift.scalar P q hB hq = l') ∧
      E.s Y' .unit (l' ≫ (Functor.LaxMonoidal.ε F).f) <
        E.s Y' (P.tensor P.dual) τ + (ε : WithTop ℝ) by
    obtain ⟨⟨tbar,hτ,hl'⟩,hcost⟩ := h
    refine ⟨tbar,⟨hτ,by rwa [hl']⟩,fun u hu => ?_⟩
    exact (cancel_mono (ScalarLift.inclusion P q)).mp (hu.1.trans hτ.symm)
  refine ⟨(ScalarLift.factor_iff P q hB hq τ l').mpr ?_,?_⟩
  · intro _ v
    let x : Y.V → Local p := k.f *ᵥ v
    let z : Matrix (img b hb F (T.word D P)).V B.V (Local p) := ∑ i, x i • (c.g * w i)
    have hz : q₀ * z =
        ((RepCat.mat l' *ᵥ v) ()) • (1 : Matrix B.V B.V (Local p)) := by
      have a : (RepCat.mat l' *ᵥ v) () = ∑ i, x i * l.val () i := by
        rw [hl]
        rw [← Matrix.mulVec_mulVec]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [a,Matrix.mul_sum,Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul,← Matrix.mul_assoc]
      change x i • (q' * w i) = _
      rw [hw,smul_smul]
    have eq : D.square F (T.word D P) *ᵥ (RepCat.mat
        (toC k (coords b hb T D F hs (P.tensor P.dual)) t) *ᵥ v) =
          fun u => (z * RepCat.mat q) u.1 u.2 := by
      let V := (Expression.obj hs (T.letters b hb F).obj hb P).V
      let g' : Matrix (img b hb F (T.word D P ⊗ D.dual (T.word D P))).V (V × V) (Local p) :=
        (coords b hb T D F hs (P.tensor P.dual)).g
      let S₀ := squareB D F b hb (T.word D P)
      let s₀ : Matrix (V × V) Y.V (Local p) := t.val
      change S₀ *ᵥ ((g' * s₀ * k.f) *ᵥ v) = _
      have a : S₀ * g' = c.g ⊗ₖ c.fᵀ := square_coords D hs c
      have b₀ : s₀ *ᵥ x = fun u => ((∑ i, x i • w i) * q') u.1 u.2 := by
        funext u
        rw [Matrix.sum_mul,Matrix.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine (congrArg (· * x i) (ht i u)).trans ?_
        rw [Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,mul_comm]
      rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,a]
      change (c.g ⊗ₖ c.fᵀ) *ᵥ (s₀ *ᵥ x) = _
      rw [b₀,square_vec]
      have z' : c.g * ((∑ i, x i • w i) * q') * c.f = z * q₀ := by
        rw [Matrix.mul_assoc,Matrix.mul_assoc _ q',qc,← Matrix.mul_assoc]
        refine congrArg (· * q₀) ?_
        rw [Matrix.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Matrix.mul_smul _ _ _
      rw [z']; rfl
    refine ⟨eq ▸ flat_mem _ z _ hz,(ell_eq hsurj _ ?_).symm⟩
    exact (congrArg _ eq).trans (flat_scalar _ z _ hz)
  · have e₁ := E.extend_into hs y .unit l
    have e₂ := E.extend_into hs y (P.tensor P.dual) t
    refine lt_of_eq_of_lt ?_ (hlt.trans_eq (congrArg (· + (ε : WithTop ℝ)) e₂))
    refine Eq.trans (congrArg (E.s _ _) ?_) e₁.symm
    have h := congrArg (fun f : F.obj (𝟙_ 𝒦) ⟶ F.obj (𝟙_ 𝒦) => f.f) (Functor.Monoidal.η_ε F)
    exact (Category.assoc _ _ _).trans ((congrArg (toC k isoU l ≫ ·) h).trans (Category.comp_id _))

/-- One system of norms from Lemma 6.1 supplies Lemma 6.2 for every
word, quotient and positive error, with no choice of new norms. -/
theorem norms_with_lifts [FiniteDimensional (Local p) H] [IsSemisimpleRing H] [BraidedCategory 𝒦]
    [F.Braided] [(F ⋙ Center.forget (RepCat (Local p) H)).Additive]
    [(F ⋙ Center.forget (RepCat (Local p) H)).Linear (Local p)] (hD : Dominant F)
    (hF : D.Spherical F) {c₀ : ℝ} {Q : WordNorms T D F c₀} (hQ : Q.Integral) :
    ∃ E : ForgottenNorms Q, ∀ (P : Expression T.obj.Index) {B : RepCat (Local p) H}
      (q : objC T D F P ⟶ B) (hB : ¬ IsZero B) (hq : Epi q) (ε : ℝ) (_hε : 0 < ε),
    ∃ (y : Expression T.obj.Index) (t : objC T D F y ⟶ objC T D F (P.tensor P.dual)),
    ∃! tbar : objC T D F y ⟶ ScalarLift.object P q,
      tbar ≫ ScalarLift.inclusion P q = t ∧
      E.s y .unit ((tbar ≫ ScalarLift.scalar P q hB hq) ≫ (Functor.LaxMonoidal.ε F).f) <
        E.s y (P.tensor P.dual) t + (ε : WithTop ℝ) := by
  obtain ⟨E⟩ := lemma_6_1 hF Q hQ
  refine ⟨E,?_⟩
  intro P B q hB hq ε hε
  exact lemma_6_2 hD hF hQ E P q hB hq ε hε

end Main

end LeanK6.Statements.Fusion
