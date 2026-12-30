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

public import LeanK6.TensorNorms.FusionNorms.Bridge
public import LeanK6.TensorNorms.FusionNorms.Forget
public import LeanK6.Algebra.Antipode.Involutivity
public import LeanK6.Algebra.Splittings.TracePerfect

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Lemma 6.1 for a braided fusion category K

L = `Local p` and C = Rep(H) (`RepCat`) for a finite-dimensional semisimple Hopf algebra H over L.
K is a braided monoidal category over L with finite direct sums, finitely many simple objects
X_i, i ∈ S (`Simples`), and two-sided duals (`TwoSided`). A central functor F : K → C is a
braided monoidal functor K → Z(C) to the Drinfeld centre of Mathlib, followed by the forgetful
functor; the isomorphisms c_{X,Y} : F(X) Y → Y F(X) of the text are the half-braidings.
F is `Dominant` if every object of C is a direct summand of some F(X), and `Spherical` if it
carries the evaluations of K to the ordinary ones, so that traces are ordinary traces.

The simplicity of the unit object of K is not used.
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

/-- The object F(X) of C = Rep(H) for a word X. -/
abbrev objC (T : Simples (Local p) 𝒦 S) (D : TwoSided 𝒦) (F : 𝒦 ⥤ Center (RepCat (Local p) H))
    (u : Expression T.obj.Index) : RepCat (Local p) H := (F ⋙ Center.forget (RepCat (Local p) H)).obj (T.word D u)

section Forgotten
variable [F.Monoidal] {c₀ : ℝ}

/-- f ⊗ h : F(X ⊗ Z) → F(Y ⊗ T) for f : F(X) → F(Y) and h : F(Z) → F(T). -/
def tensorC (F : 𝒦 ⥤ Center (RepCat (Local p) H)) [F.Monoidal] {X Y Z T : 𝒦}
    (f : (F.obj X).1 ⟶ (F.obj Y).1) (h : (F.obj Z).1 ⟶ (F.obj T).1) :
    (F.obj (X ⊗ Z)).1 ⟶ (F.obj (Y ⊗ T)).1 :=
  (Functor.OplaxMonoidal.δ F X Z).f ≫ (f ⊗ₘ h) ≫ (Functor.LaxMonoidal.μ F Y T).f

/-- (6.1): additive norms s on the spaces Hom_C(FX,FY), for words X, Y of K, with
s(F(a)) ≥ r(a), s(g ∘ f) ≥ s(g) + s(f), s(f ⊗ h) = s(f) + s(h), s(id₁) = 0 and
0 ≤ s^# − s ≤ c. -/
structure ForgottenNorms (Q : WordNorms T D F c₀) where
  s : ∀ u v : Expression T.obj.Index, (objC T D F u ⟶ objC T D F v) → WithTop ℝ
  norm : ∀ u v : Expression T.obj.Index, IsNorm (ν p) (s u v)
  above : ∀ (u v : Expression T.obj.Index) (a : T.word D u ⟶ T.word D v),
    Q.r u v a ≤ s u v ((F ⋙ Center.forget (RepCat (Local p) H)).map a)
  comp : ∀ (u v w : Expression T.obj.Index) (f : objC T D F u ⟶ objC T D F v) (g : objC T D F v ⟶ objC T D F w),
    s v w g + s u v f ≤ s u w (f ≫ g)
  tensor : ∀ (u v w z : Expression T.obj.Index) (f : objC T D F u ⟶ objC T D F v)
    (h : objC T D F w ⟶ objC T D F z),
    s (u.tensor w) (v.tensor z) (tensorC F f h) = s u v f + s w z h
  unit : s .unit .unit (𝟙 _) = 0
  c : ℝ
  nonneg : 0 ≤ c
  sharp : ∀ u v, TraceMinimum (ν p) (s u v) (s v u)
    (fun f g => Matrix.trace (RepCat.mat (f ≫ g))) c

variable {Q : WordNorms T D F c₀} (E : ForgottenNorms Q)

theorem ForgottenNorms.gap (u v : Expression T.obj.Index)
    [Module.Finite (Local p) (objC T D F u ⟶ objC T D F v)]
    (e : (objC T D F v ⟶ objC T D F u) ≃ₗ[Local p] Dual (Local p) (objC T D F u ⟶ objC T D F v))
    (he : ∀ g f, e g f = Matrix.trace (RepCat.mat (f ≫ g))) :
    PairingGap (ν p) (E.s u v) (E.s v u) e E.c := by
  refine gap_of_trace_minimum (E.norm u v) (local_balls p) (ν_surjective p) e ?_
    (E.norm v u) (E.sharp v u)
  intro g f
  rw [he,RepCat.mat_comp,RepCat.mat_comp,Matrix.trace_mul_comm]

theorem ForgottenNorms.minimum [BraidedCategory 𝒦]
    [(F ⋙ Center.forget (RepCat (Local p) H)).Additive] (hQ : Q.Integral)
    {n} (u : Fin n → Expression T.obj.Index) :
    SumMinimum (objC T D F) E.s u (.sum u)
      (fun i => (F ⋙ Center.forget (RepCat (Local p) H)).map (biproduct.ι (fun j => T.word D (u j)) i))
      (fun i => (F ⋙ Center.forget (RepCat (Local p) H)).map (biproduct.π (fun j => T.word D (u j)) i)) := by
  let G := F ⋙ Center.forget (RepCat (Local p) H)
  refine sum_minimum E.norm E.comp ?_ (fun i => (hQ.inc u i).trans (E.above _ _ _))
    (fun i => (hQ.proj u i).trans (E.above _ _ _))
  have e := congrArg (fun f => G.map f) (biproduct.total (f := fun j => T.word D (u j)))
  simp only [Functor.map_sum,Functor.map_comp] at e
  exact e.trans (G.map_id _)

end Forgotten

section Coordinates
variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (Local p) H}
  {hb : Fits b t} {X Y Z : 𝒦} {U V W' : LeanK6.Power.Half.Double.Letter.{0} t (read b)}

variable (b hb F) in
omit [Preadditive 𝒦] [Linear (Local p) 𝒦] [MonoidalCategory 𝒦] [HasFiniteBiproducts 𝒦] in
/-- The matrix of a morphism F(X) → F(Y) of C. -/
def matC (f : (F.obj X).1 ⟶ (F.obj Y).1) : Matrix (img b hb F Y).V (img b hb F X).V (Local p) :=
  RepCat.mat f

omit [Preadditive 𝒦] [Linear (Local p) 𝒦] [MonoidalCategory 𝒦] [HasFiniteBiproducts 𝒦] in
/-- A morphism of C between F(X) and F(Y) in the coordinates e, e'. -/
def toC (e : LeanK6.Simple.Iso (img b hb F X) U) (e' : LeanK6.Simple.Iso (img b hb F Y) V) :
    arrows U.R V.R ≃ₗ[Local p] ((F.obj X).1 ⟶ (F.obj Y).1) where
  toFun m := RepCat.ofMat (X := (F.obj X).1) (Y := (F.obj Y).1) (e'.g * m.val * e.f)
    ((mem_arrows b hb _ _ _).mp (arrows.comp (arrows.comp e'.hg.1 m.property) e.hf.1))
  invFun f := ⟨e'.f * matC F b hb f * e.g,
    arrows.comp (arrows.comp e'.hf.1 ((mem_arrows b hb _ _ _).mpr (RepCat.maps f))) e.hg.1⟩
  map_add' f g := RepCat.hom_ext (show e'.g * (f.val + g.val) * e.f = _ by
    rw [Matrix.mul_add,Matrix.add_mul]; rfl)
  map_smul' c f := RepCat.hom_ext (show e'.g * (c • f.val) * e.f = _ by
    rw [Matrix.mul_smul,Matrix.smul_mul]; rfl)
  left_inv f := by
    apply Subtype.ext
    change e'.f * (e'.g * f.val * e.f) * e.g = f.val
    rw [Matrix.mul_assoc,Matrix.mul_assoc _ e.f,e.fg,Matrix.mul_one,← Matrix.mul_assoc,
      e'.fg,Matrix.one_mul]
  right_inv f := by
    apply RepCat.hom_ext
    change e'.g * (e'.f * matC F b hb f *
      e.g) * e.f = RepCat.mat f
    rw [Matrix.mul_assoc,Matrix.mul_assoc _ e.g,e.gf,Matrix.mul_one,← Matrix.mul_assoc,
      e'.gf]
    exact Matrix.one_mul _

variable (e : LeanK6.Simple.Iso (img b hb F X) U) (e' : LeanK6.Simple.Iso (img b hb F Y) V)
  (e'' : LeanK6.Simple.Iso (img b hb F Z) W')

omit [Preadditive 𝒦] [Linear (Local p) 𝒦] [MonoidalCategory 𝒦] [HasFiniteBiproducts 𝒦] in
theorem toC_mat (m : arrows U.R V.R) :
    matC F b hb (toC e e' m) =
      e'.g * m.val * e.f := rfl

omit [Preadditive 𝒦] [Linear (Local p) 𝒦] [MonoidalCategory 𝒦] [HasFiniteBiproducts 𝒦] in
theorem toC_comp (f : arrows U.R V.R) (g : arrows V.R W'.R) :
    toC e e'' ⟨g.val * f.val,arrows.comp g.property f.property⟩ = toC e e' f ≫ toC e' e'' g := by
  apply RepCat.hom_ext
  change e''.g * (g.val * f.val) * e.f = e''.g * g.val * e'.f * (e'.g * f.val * e.f)
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc e'.f e'.g,e'.fg,Matrix.one_mul]

omit [Preadditive 𝒦] [Linear (Local p) 𝒦] [MonoidalCategory 𝒦] [HasFiniteBiproducts 𝒦] in
theorem toC_val (a : X ⟶ Y) : toC e e' ⟨val e e' a,(val_maps e e' a).1⟩ =
    (F ⋙ Center.forget (RepCat (Local p) H)).map a := by
  apply RepCat.hom_ext
  change e'.g * (e'.f * mapMat b hb F a * e.g) * e.f = mapMat b hb F a
  rw [Matrix.mul_assoc,Matrix.mul_assoc _ e.g,e.gf,Matrix.mul_one,← Matrix.mul_assoc,e'.gf]
  exact Matrix.one_mul _

omit [Preadditive 𝒦] [Linear (Local p) 𝒦] [MonoidalCategory 𝒦] [HasFiniteBiproducts 𝒦] in
theorem toC_trace (f : arrows U.R V.R) (g : arrows V.R U.R) :
    Matrix.trace (RepCat.mat (toC e e' f ≫ toC e' e g)) = Matrix.trace (g.val * f.val) := by
  rw [← toC_comp]
  change Matrix.trace (e.g * (g.val * f.val) * e.f) = _
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,e.fg,Matrix.one_mul]

variable [F.Monoidal]

omit [Preadditive 𝒦] [Linear (Local p) 𝒦] [HasFiniteBiproducts 𝒦] in
theorem toC_tensor {X' Y' : 𝒦} {U' V' : LeanK6.Power.Half.Double.Letter.{0} t (read b)}
    (k : LeanK6.Simple.Iso (img b hb F X') U') (k' : LeanK6.Simple.Iso (img b hb F Y') V')
    (f : arrows U.R V.R) (h : arrows U'.R V'.R) :
    toC (isoT e k) (isoT e' k') ⟨f.val ⊗ₖ h.val,arrows.tensor (read_valid b hb) f.property h.property⟩ =
      tensorC F (toC e e' f) (toC k k' h) := by
  apply RepCat.hom_ext
  change muM b hb F Y Y' * (e'.g ⊗ₖ k'.g) * (f.val ⊗ₖ h.val) * ((e.f ⊗ₖ k.f) * deltaM b hb F X X') =
    muM b hb F Y Y' * ((e'.g * f.val * e.f) ⊗ₖ (k'.g * h.val * k.f)) * deltaM b hb F X X'
  rw [Matrix.mul_kronecker_mul,Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_assoc]

omit [Preadditive 𝒦] [Linear (Local p) 𝒦] [HasFiniteBiproducts 𝒦] in
theorem toC_unit : toC (F := F) (isoU (b := b) (hb := hb)) isoU ⟨1,arrows.ident _⟩ = 𝟙 _ := by
  apply RepCat.hom_ext
  change epsM b hb F * (1 : Matrix Unit Unit (Local p)) * etaM b hb F = 1
  rw [Matrix.mul_one]
  exact eps_eta
end Coordinates

section Integral
variable [BraidedCategory 𝒦] [F.Braided] [F.Faithful]
  [(F ⋙ Center.forget (RepCat (Local p) H)).Additive]
  [(F ⋙ Center.forget (RepCat (Local p) H)).Linear (Local p)]
  {ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t}
  {U V : LeanK6.Power.Half.Double.Letter.{0} t (read b)} {c₀ : ℝ} (Q : WordNorms T D F c₀)
local notation "𝓘" => Model.interpret T D F

theorem central_support [DecidableEq S] (u : Fus.Form b hb (T.letters b hb F) U)
    (v : Fus.Form b hb (T.letters b hb F) V)
    (f : T.word D (𝓘 u).word ⟶ T.word D (𝓘 v).word) (hf : 0 ≤ Q.r _ _ f)
    {M : Matrix V.V U.V (Local p)} (h : val (𝓘 u).e (𝓘 v).e f = M) :
    (Q.central (b := b) (hb := hb)).Support u v M := by
  subst h
  refine ⟨⟨f,rfl⟩,?_⟩
  change 0 ≤ Q.r _ _ ((homEquiv T D F u v).symm (homEquiv T D F u v f))
  rwa [LinearEquiv.symm_apply_apply]

/-- The integrality of the structural maps of K, in coordinates. -/
theorem central_ribbon [DecidableEq S] (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
    (hF : D.Spherical F) (hQ : Q.Integral) : (Q.central (b := b) (hb := hb)).Ribbon hs := by
  have C : Calculus (b := b) (hb := hb) (Λ := T.letters b hb F) hs
      (fun {U V} u v f => (Q.central (b := b) (hb := hb)).Support u v f) := {
    comp := fun hg hf => hg.comp hf
    tensor := fun hf hg => hf.tensor hg
    ident := fun u => central_support Q _ _ _ (hQ.ident _) (val_id _)
    assoc := fun u v w =>
      ⟨central_support Q ((u.tensor v).tensor w) (u.tensor (v.tensor w)) _ (hQ.assoc _ _ _).1
        (val_assoc _ _ _),
      central_support Q (u.tensor (v.tensor w)) ((u.tensor v).tensor w) _ (hQ.assoc _ _ _).2
        (val_assoc_inv _ _ _)⟩
    lunit := fun u => ⟨central_support Q (.tensor .unit u) u _ (hQ.left _).1 (val_left _),
      central_support Q u (.tensor .unit u) _ (hQ.left _).2 (val_left_inv _)⟩
    runit := fun u => ⟨central_support Q (.tensor u .unit) u _ (hQ.right _).1 (val_right _),
      central_support Q u (.tensor u .unit) _ (hQ.right _).2 (val_right_inv _)⟩
    cup := fun u => central_support Q .unit ((u.dual hs).tensor u) _ (hQ.coev _).2
      (D.val_coevR hs _ hF)
    cupLeft := fun u => central_support Q .unit (u.tensor (u.dual hs)) _ (hQ.coev _).1
      (D.val_coev hs _)
    capLeft := fun u => central_support Q ((u.dual hs).tensor u) .unit _ (hQ.ev _).1
      (D.val_ev hs _)
    cap := fun u => central_support Q (u.tensor (u.dual hs)) .unit _ (hQ.ev _).2
      (D.val_evR hs _ hF) }
  exact {
    ident := C.ident
    inc := fun u i => central_support Q (u i) (.sum u) _ (hQ.inc (fun i => (𝓘 (u i)).word) i) (val_ι _ i)
    proj := fun u i => central_support Q (.sum u) (u i) _ (hQ.proj (fun i => (𝓘 (u i)).word) i) (val_π _ i)
    assoc := C.assoc
    lunit := C.lunit
    runit := C.runit
    dunit := C.dunit
    reverse := C.reverse
    pivot := C.pivot
    braid := fun u v => central_support Q (u.tensor v) (v.tensor u) _ (hQ.braid _ _).1
      (val_braid _ _)
    unbraid := fun u v => central_support Q (v.tensor u) (u.tensor v) _ (hQ.braid _ _).2
      (val_inv _ _ _ (val_braid _ _) (inverse_right _ _ (read_reverse b hb hs)))
    cup := C.cup
    cupLeft := C.cupLeft
    capLeft := C.capLeft
    cap := C.cap }

/-- Norms on the forms give norms on the spaces Hom_C(FX,FY). -/
def ForgottenNorms.ofForms [DecidableEq S]
    (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
    (M : Fus.Forgotten b hb (T.letters b hb F)) (hM : (Q.central (b := b) (hb := hb)).Controls M)
    (perfect : ∀ X Y : 𝒦,
      ∃ e : ((F.obj Y).1 ⟶ (F.obj X).1) ≃ₗ[Local p] Dual (Local p) ((F.obj X).1 ⟶ (F.obj Y).1),
        ∀ g f, e g f = Matrix.trace (RepCat.mat (f ≫ g))) :
    ForgottenNorms Q where
  s u v := M.gauge (wform b hb T F hs u) (wform b hb T F hs v) ∘
    (toC (coords b hb T D F hs u) (coords b hb T D F hs v)).symm
  norm u v := (M.norm _ _).pullback (toC _ _).symm.toLinearMap (toC _ _).symm.injective
  above u v a := by
    have key : ∀ (x : Model (hb := hb) T D F _) (y : Model (hb := hb) T D F _),
        𝓘 (wform b hb T F hs u) = x → 𝓘 (wform b hb T F hs v) = y →
        ∀ a : T.word D x.word ⟶ T.word D y.word, Q.r x.word y.word a ≤
          M.gauge (wform b hb T F hs u) (wform b hb T F hs v) ⟨val x.e y.e a,(val_maps _ _ a).1⟩ := by
      rintro _ _ rfl rfl a
      have h := hM (wform b hb T F hs u) (wform b hb T F hs v) (homEquiv T D F _ _ a)
      change Q.r _ _ ((homEquiv T D F _ _).symm (homEquiv T D F _ _ a)) ≤ _ at h
      rwa [LinearEquiv.symm_apply_apply] at h
    refine (key _ _ (interpret_wform b hb T D F hs u) (interpret_wform b hb T D F hs v) a).trans_eq ?_
    refine congrArg (M.gauge _ _) ?_
    rw [LinearEquiv.eq_symm_apply]
    exact toC_val _ _ a
  comp u v w f g := by
    obtain ⟨f,rfl⟩ := (toC (coords b hb T D F hs u) (coords b hb T D F hs v)).surjective f
    obtain ⟨g,rfl⟩ := (toC (coords b hb T D F hs v) (coords b hb T D F hs w)).surjective g
    rw [← toC_comp]
    simp only [Function.comp_apply,LinearEquiv.symm_apply_apply]
    exact M.comp _ _ _ g f
  tensor u v w z f h := by
    obtain ⟨f,rfl⟩ := (toC (coords b hb T D F hs u) (coords b hb T D F hs v)).surjective f
    obtain ⟨h,rfl⟩ := (toC (coords b hb T D F hs w) (coords b hb T D F hs z)).surjective h
    rw [← toC_tensor]
    simp only [Function.comp_apply,LinearEquiv.symm_apply_apply]
    refine Eq.trans (congrArg (M.gauge _ _) ?_) (M.tensor _ _ _ _ f h)
    exact LinearEquiv.symm_apply_apply (toC (coords b hb T D F hs (u.tensor w))
      (coords b hb T D F hs (v.tensor z))) _
  unit := by
    refine Eq.trans (congrArg (M.gauge _ _) ?_) M.unit
    rw [LinearEquiv.symm_apply_eq]
    exact toC_unit.symm
  c := M.C
  nonneg := M.nonneg
  sharp v u := by
    let i := toC (coords b hb T D F hs u) (coords b hb T D F hs v)
    let j := toC (coords b hb T D F hs v) (coords b hb T D F hs u)
    have : Module.Finite (Local p) (objC T D F u ⟶ objC T D F v) :=
      Module.Finite.equiv i
    have : Module.Finite (Local p) ((F.obj (T.word D u)).1 ⟶ (F.obj (T.word D v)).1) :=
      Module.Finite.equiv i
    obtain ⟨e,he⟩ := perfect (T.word D u) (T.word D v)
    refine trace_minimum_of_gap ((M.norm _ _).pullback i.symm.toLinearMap i.symm.injective)
      (local_balls p) (ν_surjective p) e ?_ ?_
    · intro g f
      exact (he g f).trans (Matrix.trace_mul_comm (RepCat.mat g) (RepCat.mat f))
    exact gap_transport (M.norm _ _) (fun x r h => local_spherical p x r h) (ν_surjective p) i j e
      (M.gap _ _ _ fun g f => (he (j g) (i f)).trans (toC_trace _ _ f g))
end Integral

omit [Preadditive 𝒦] [Linear (Local p) 𝒦] [MonoidalCategory 𝒦] [HasFiniteBiproducts 𝒦] in
/-- The trace pairing used in (6.1) is perfect. -/
theorem trace_perfect [FiniteDimensional (Local p) H] [IsSemisimpleRing H] (X Y : 𝒦) :
    ∃ e : ((F.obj Y).1 ⟶ (F.obj X).1) ≃ₗ[Local p] Dual (Local p) ((F.obj X).1 ⟶ (F.obj Y).1),
      ∀ g f, e g f = Matrix.trace (RepCat.mat (f ≫ g)) := by
  classical
  obtain ⟨m,d,hd,⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed (Local p) H
  let b := splitBasis (F := Local p) (d := d) e
  have hb : Fits b (matrixTable d) := split_fits e
  let i := toC (F := F) (LeanK6.Simple.Iso.refl (img b hb F X)) (LeanK6.Simple.Iso.refl (img b hb F Y))
  let j := toC (F := F) (LeanK6.Simple.Iso.refl (img b hb F Y)) (LeanK6.Simple.Iso.refl (img b hb F X))
  refine ⟨j.symm.trans ((LeanK6.Power.Half.arrows.tracePerfect _ _).trans i.symm.dualMap),
    fun g f => ?_⟩
  refine Eq.trans ?_ (congrArg₂ (fun f g => Matrix.trace (RepCat.mat (f ≫ g)))
    (i.apply_symm_apply f) (j.apply_symm_apply g))
  exact (toC_trace _ _ _ _).symm

/-- **Lemma 6.1** for a general K. Let r be additive norms on the morphism spaces between
words in K, superadditive for composition and tensor product, with 0 ≤ r^# − r ≤ c₀, such that
the identities, the structural isomorphisms and their inverses, the coevaluations and the
evaluations are integral. Then there are additive norms s on the spaces Hom_C(FX,FY)
with (6.1). -/
theorem lemma_6_1 [FiniteDimensional (Local p) H] [IsSemisimpleRing H] [BraidedCategory 𝒦]
    [F.Braided] [(F ⋙ Center.forget (RepCat (Local p) H)).Additive]
    [(F ⋙ Center.forget (RepCat (Local p) H)).Linear (Local p)] (hF : D.Spherical F)
    {c₀ : ℝ} (Q : WordNorms T D F c₀) (hQ : Q.Integral) : Nonempty (ForgottenNorms Q) := by
  classical
  let : F.Faithful := Q.faithful
  obtain ⟨m,d,hd,⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed (Local p) H
  have hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)) :=
    LeanK6.TraceBounds.AntipodeTrace.antipode_involutive
  let b := splitBasis (F := Local p) (d := d) e
  have hb : Fits b (matrixTable d) := split_fits e
  obtain ⟨M,hM⟩ := (Q.central (b := b) (hb := hb)).forget (central_ribbon Q hs hF hQ)
    (fun U V => ⟨LeanK6.Power.Half.arrows.tracePerfect U.R V.R,fun _ _ => rfl⟩)
  exact ⟨ForgottenNorms.ofForms Q hs M hM (trace_perfect (F := F))⟩

end LeanK6.Statements.Fusion
