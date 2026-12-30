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

public import LeanK6.TensorNorms.Filtrations.Bending
public import LeanK6.TensorNorms.FusionNorms.Entry

@[expose] public section

/-!
# Bending isomorphisms for the scalar-lifting problem in K
-/

attribute [local implicit_reducible]
  LeanK6.Power.Half.Double.Letter.tensor
  LeanK6.Power.Half.Double.Letter.empty
  LeanK6.Flag.TensorSlots.State.contra
  LeanK6.Flag.TensorSlots.Layout.xi
  LeanK6.Flag.TensorSlots.Layout.power
  LeanK6.Flag.TensorSlots.State.sumWord

noncomputable section
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Fus.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
namespace Fold
/- Specialization of both exterior factors to the scalar field before extension to the
valued field. -/
section Scalars
variable {F P B : Type} [Field F] [Fintype P] [DecidableEq P]
    [Fintype B] [DecidableEq B]

abbrev ScalarFiber (q : Matrix B P F) : Type := ↥(Fiber q F F)

abbrev ScalarBend {X : Type*} {A T : Type}
    [AddCommGroup A] [Module F A] [AddCommGroup T] [Module F T]
    (G : Aux F X P) (q : Matrix B P F)
    (a : A → WithTop ℝ) (d : T → WithTop ℝ) (r : A →ₗ[F] T) :=
  Bend G q F F a d r

abbrev pointEval (F : Type) [Field F] := (TensorProduct.lid F F).toLinearMap

abbrev sample {q : Matrix B P F} (y : ScalarFiber q) :=
  sliced (pointEval F) (underlying q F F y)

abbrev ScalarTensor (F : Type) [Field F] := F ⊗[F] F

abbrev scalarDrop {q : Matrix B P F} (y : ScalarFiber q) :=
  drop q F F y

def scalarMk {X : Type*} {A T : Type}
    [AddCommGroup A] [Module F A] [AddCommGroup T] [Module F T]
    {G : Aux F X P} {q : Matrix B P F}
    {a : A → WithTop ℝ} {d : T → WithTop ℝ} {r : A →ₗ[F] T}
    (label : G.Label)
    (s : A → Fin (G.size label) → ScalarFiber q)
    (t : T → Fin (G.size label) → ScalarTensor F)
    (comp : ∀ z i, scalarDrop (s z i) = t (r z) i)
    (hp : ∀ z, G.goodPair label (fun i => sample (s z i)))
    (hr : ∀ z, G.goodRow label (fun i => pointEval F (t z i)))
    (hz : G.row label 0 = ⊤)
    (ep : ∀ z, G.pair label (fun i => sample (s z i)) = a z)
    (er : ∀ z, G.row label (fun i => pointEval F (t z i)) = d z) :
    ScalarBend G q a d r where
  label := label
  test := fun _ => pointEval F
  before := s
  after := t
  compatible := comp
  admissiblePair := hp
  admissibleRow := hr
  zero := hz
  isoPair := ep
  isoRow := er

end Scalars

variable {F A B C D E : Type} [Field F] [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E]

omit [Fintype B] [Fintype C] [DecidableEq C] in
theorem post (e : A ≃ B) (f : Matrix A C F) (b : B) (c : C) :
    (perm F e * f) b c = f (e.symm b) c := by
  simp [Matrix.mul_apply,perm,← Equiv.symm_apply_eq e]

omit [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C] in
theorem pre (e : A ≃ B) (f : Matrix C B F) (c : C) (a : A) :
    (f * perm F e) c a = f c (e a) := by
  simp [Matrix.mul_apply,perm]

def north (f : Matrix (A × B) C F) : Matrix B (A × C) F :=
  Matrix.of fun b z => f (z.1,b) z.2

def south (f : Matrix (A × B) C F) : Matrix A (C × B) F :=
  Matrix.of fun a z => f (a,z.2) z.1

omit [Fintype C] [DecidableEq C] in
theorem curlN (f : Matrix (A × B) C F) :
    perm F (Equiv.punitProd B) *
      ((Duality.cap F A ⊗ₖ (1 : Matrix B B F)) *
        (perm F (Equiv.prodAssoc A A B).symm * ((1 : Matrix A A F) ⊗ₖ f))) = north f := by
  ext b ⟨a,c⟩
  rw [post,Matrix.mul_apply]
  simp [post,Duality.cap,Fintype.sum_prod_type,Matrix.one_apply,
    north,ite_mul,mul_ite,Finset.sum_ite_irrel]

omit [Fintype B] [DecidableEq B] in
theorem uncurlN (f : Matrix (A × B) C F) :
    ((1 : Matrix A A F) ⊗ₖ north f) * (perm F (Equiv.prodAssoc A A C) *
      ((Duality.cup F A ⊗ₖ (1 : Matrix C C F)) * perm F (Equiv.punitProd C).symm)) = f := by
  ext ⟨a,b⟩ c
  rw [Matrix.mul_apply]
  simp [post,pre,Duality.cup,Duality.cap,Fintype.sum_prod_type,Matrix.one_apply,
    north,ite_mul,mul_ite]

omit [Fintype C] [DecidableEq C] in
theorem curlS (f : Matrix (A × B) C F) :
    perm F (Equiv.prodPUnit A) * (((1 : Matrix A A F) ⊗ₖ Duality.cap F B) *
      (perm F (Equiv.prodAssoc A B B) * (f ⊗ₖ (1 : Matrix B B F)))) = south f := by
  ext a ⟨c,b⟩
  rw [post,Matrix.mul_apply]
  simp [post,Duality.cap,Fintype.sum_prod_type,Matrix.one_apply,
    south,ite_mul,mul_ite]

omit [Fintype A] [DecidableEq A] in
theorem uncurlS (f : Matrix (A × B) C F) :
    (south f ⊗ₖ (1 : Matrix B B F)) * (perm F (Equiv.prodAssoc C B B).symm *
      (((1 : Matrix C C F) ⊗ₖ Duality.cup F B) * perm F (Equiv.prodPUnit C).symm)) = f := by
  ext ⟨a,b⟩ c
  rw [Matrix.mul_apply]
  simp [post,pre,Duality.cup,Duality.cap,Fintype.sum_prod_type,Matrix.one_apply,
    south,mul_ite,Finset.sum_ite_irrel]

end Fold
end LeanK6.Power.Half.Double.Fus.Forgotten

end

noncomputable section
set_option maxHeartbeats 310000
set_option synthInstance.maxHeartbeats 70000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Fus.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
set_option synthInstance.maxSize 8192
open LeanK6.Flag
attribute [local instance] tpFinite
variable {p : ℕ} [Fact p.Prime] {H : Type} [Ring H] [HopfAlgebra (Local p) H]
    {m : ℕ} {d : Fin m → ℕ} [∀ j, NeZero (d j)] {b : Basis (BlockIx d) (Local p) H}
    {hb : Fits b (matrixTable d)} {Sm : Type} {Λ : Labels Sm (LeanK6.Power.Half.Double.Letter.{0} (matrixTable d) (read b))} [Dominant b hb Λ] {M : Forgotten b hb Λ}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))} (R : M.Ribbon hs)
    {U V W Z P X D J Y : Letter.{0} (matrixTable d) (read b)}
local notation "K" => Local p
local notation "𝐆" => Dominant.word b hb Λ
local notation "𝒢" => (Dominant.form : Form b hb Λ (Dominant.word b hb Λ))
local notation "pr" => Letter.tensor b hb (read_valid b hb)
local notation "Q" => State.contra b hb hs P
local notation "pw" => Layout.power b hb hs P
local notation "xi₀" => Layout.xi b hb hs P
local notation "cc" => Cross.coord K
local notation "hv" => read_valid b hb
local notation "hr" => read_reverse b hb hs
variable {u : Form b hb Λ U} {v : Form b hb Λ V} {w : Form b hb Λ W} {z : Form b hb Λ Z}
namespace Fold
variable {c : Value}
open Ribbon

include R in
theorem N {f : Matrix (U.V × V.V) W.V K} (h : M.Cost w (u.tensor v) f c) :
    M.Cost ((u.dual hs).tensor w) v (north f) c := by
  rw [← curlN]
  exact (((h.left (R.ident (u.dual hs))).post (R.assoc (u.dual hs) u v).2).post
    ((R.capLeft u).place (R.ident v))).post (R.lunit v).1

include R in
theorem N' {f : Matrix (U.V × V.V) W.V K} (h : M.Cost ((u.dual hs).tensor w) v (north f) c) :
    M.Cost w (u.tensor v) f c := by
  have e := (h.left (R.ident u)).pre ((R.assoc u (u.dual hs) w).1.stitch
    (((R.cupLeft u).place (R.ident w)).stitch (R.lunit w).2))
  exact (congrArg (fun a => M.Cost w (u.tensor v) a c) (uncurlN f)).mp e

include R in
theorem S {f : Matrix (U.V × V.V) W.V K} (h : M.Cost w (u.tensor v) f c) :
    M.Cost (w.tensor (v.dual hs)) u (south f) c := by
  rw [← curlS]
  exact (((h.right (R.ident (v.dual hs))).post (R.assoc u v (v.dual hs)).1).post
    ((R.ident u).place (R.cap v))).post (R.runit u).1

include R in
theorem S' {f : Matrix (U.V × V.V) W.V K} (h : M.Cost (w.tensor (v.dual hs)) u (south f) c) :
    M.Cost w (u.tensor v) f c := by
  have e := (h.right (R.ident v)).pre ((R.assoc w (v.dual hs) v).2.stitch
    (((R.ident w).place (R.cup v)).stitch (R.runit w).2))
  exact (congrArg (fun a => M.Cost w (u.tensor v) a c) (uncurlS f)).mp e

def source (hs : Function.Involutive (HopfAlgebra.antipode K (A := H))) (u : Form b hb Λ U) (v : Form b hb Λ V) :=
  ((u.dual hs).tensor 𝒢).tensor (v.dual hs)

include R in
theorem turn_rate (u : Form b hb Λ U) (v : Form b hb Λ V) (w : Form b hb Λ W)
    (f : Matrix (U.V × W.V × V.V) (𝐆).V K)
    (h : f ∈ arrows (𝐆).R (pr U (pr W V)).R) :
    south (north f) ∈ arrows (pr (pr (State.contra b hb hs U) 𝐆) (State.contra b hb hs V)).R W.R ∧
    M.rate (source hs u v) w (south (north f)) = M.rate 𝒢 (u.tensor (w.tensor v)) f := by
  have h₁ := S R (N R (Cost.exact_rate M 𝒢 (u.tensor (w.tensor v)) h))
  refine ⟨h₁.choose,le_antisymm ?_ h₁.bound⟩
  exact (N' R (S' R (Cost.exact_rate M (source hs u v) w h₁.choose))).bound

end Fold
end LeanK6.Power.Half.Double.Fus.Forgotten

end

noncomputable section
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Fus.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
open LeanK6.TraceBounds.Center
attribute [local instance] tpFinite
open LeanK6.Flag
namespace Fold
variable {p : ℕ} [Fact p.Prime] {H : Type} [Ring H] [HopfAlgebra (Local p) H]
    {m : ℕ} {d : Fin m → ℕ} [∀ j, NeZero (d j)] {b : Basis (BlockIx d) (Local p) H}
    {hb : Fits b (matrixTable d)} {Sm : Type} {Λ : Labels Sm (LeanK6.Power.Half.Double.Letter.{0} (matrixTable d) (read b))} [Dominant b hb Λ] {M : Forgotten b hb Λ}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))} (R : M.Ribbon hs)
    {U V W Z P X D J Y : Letter.{0} (matrixTable d) (read b)}
local notation "K" => Local p
local notation "𝐆" => Dominant.word b hb Λ
local notation "𝒢" => (Dominant.form : Form b hb Λ (Dominant.word b hb Λ))
local notation "pr" => Letter.tensor b hb (read_valid b hb)
local notation "Q" => State.contra b hb hs P
local notation "pw" => Layout.power b hb hs P
local notation "xi₀" => Layout.xi b hb hs P
variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    {q : Matrix B P.V (Local p)} {g : Matrix P.V B (Local p)}
    (C : Action (matrixTable d) (Local p) B) (hq : State.good P.R C q) (hg : q * g = 1)
    (balls : ScalarBalls (ν p)) (full : Function.Surjective (ν p))
local notation "hr" => read_reverse b hb hs
local notation "hv" => read_valid b hb
local notation "P₁" => Layout.powerChart b hb hs P (site hg) (Cross.coord K P.V P.V)
local notation "joint" => Letter.R (State.contra b hb hs P)
open LeanK6.Flag.TensorSlots.Regular.FusCover
open LeanK6.Flag.TensorCut
set_option synthInstance.maxSize 8192
variable (u : Form b hb Λ U) (v : Form b hb Λ V) (x : Form b hb Λ X) (p₀ : Form b hb Λ P)
local notation "unit₀" => Letter.empty b hb hv
local notation "idx" => (U.V × (Letter.V (Dominant.word b hb Λ))) × V.V
local notation "bay" => pr P Q
local notation "sin₀" => Site.sandwich (Z := Inclusion.U (site hg)) U.V V.V (Site.oneStep b P hg)
local notation "sout" => Site.sandwich (Z := Inclusion.U (site hg)) U.V V.V (Site.rowStep q)
local notation "label₀" => source hs u v
local notation "arr" => (U.V → K) ⊗[K] ((Inclusion.U (site hg)) ⊗[K] (V.V → K))

def chart (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
    {Sm : Type} (Λ : Labels Sm (Letter.{0} (matrixTable d) (read b))) [Dominant b hb Λ]
    (U W V : Letter.{0} (matrixTable d) (read b)) (z : U.V × W.V × V.V → K) :=
  south (north (column b hb Λ (Letter.tensor b hb (read_valid b hb) U
    (Letter.tensor b hb (read_valid b hb) W V)) z).val)

include R in
theorem pricing (w : Form b hb Λ W) (z : U.V × W.V × V.V → K) :
    chart b hb Λ U W V z ∈ arrows (pr (pr (State.contra b hb hs U) 𝐆) (State.contra b hb hs V)).R W.R ∧
    M.rate label₀ w (chart b hb Λ U W V z) = M.alpha (u.tensor (w.tensor v)) z := by
  let f := column b hb Λ (pr U (pr W V)) z
  obtain ⟨h,k⟩ := turn_rate R u v w f.val f.property
  exact ⟨h,k.trans (M.rate_of 𝒢 (u.tensor (w.tensor v)) _ f.property)⟩

include hq in
omit [∀ (j : Fin m), NeZero (d j)] in
theorem pinpoint (z : arr) (a : idx) :
    ∃ y : ScalarFiber q,
      (∀ i j, Site.mat y i j = chart b hb Λ U bay V (sin₀ z) (i,j) a) ∧
      Factors.ell q y = chart b hb Λ U unit₀ V (sout z) () a := by
  obtain ⟨y,hy,ky⟩ := Site.FusSite.col_slice b hb hs P U V C hq hg z a.1.1 a.2 a.1.2
  exact ⟨y,fun i j => hy (i,j),ky⟩
end Fold
end LeanK6.Power.Half.Double.Fus.Forgotten

end

noncomputable section
set_option maxHeartbeats 245000
set_option synthInstance.maxHeartbeats 65000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Fus.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
set_option synthInstance.maxSize 8192
open LeanK6.Flag
attribute [local instance] tpFinite

namespace Fold
open LeanK6.Flag.TensorCut
variable {F P B A D U V : Type} [Field F] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    {q : Matrix B P F} {n : ℕ} (e : A ≃ Fin n) (m : Matrix (P × P) A F)
    (r : Matrix Unit A F)

def pointRow (i : Fin n) : F ⊗[F] F :=
  (TensorProduct.lid F F).symm (r () (e.symm i))

theorem pointRow_at (y : Fiber q F F) (i : Fin n) (h : Factors.ell q y = r () (e.symm i)) :
    drop q F F y = pointRow e r i :=
  (TensorProduct.lid F F).injective (h.trans ((TensorProduct.lid F F).apply_symm_apply _).symm)

theorem pointRow_eq :
    Samples.row e (fun i => (TensorProduct.lid F F).toLinearMap (pointRow e r i)) = r := by
  ext a b
  cases a
  simp [Samples.row,pointRow]

theorem pointPair_eq (f : A → Fiber q F F)
    (h : ∀ a i j, Site.mat (f a) i j = m (i,j) a) :
    Samples.pair e (fun i => sliced (TensorProduct.lid F F).toLinearMap
      (underlying q F F (f (e.symm i)))) = m := by
  ext ⟨i,j⟩ a
  simp only [Samples.pair,Matrix.of_apply,e.symm_apply_apply,Site.sliced_plain]
  exact h a i j

theorem pointRow_zero : Samples.row e (0 : Fin n → F) = 0 := rfl

end Fold
end LeanK6.Power.Half.Double.Fus.Forgotten

end

noncomputable section
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 8192
namespace LeanK6.Power.Half.Double.Fus.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
open LeanK6.Flag.TensorSlots.Regular.Channels LeanK6.TraceBounds.Center
attribute [local instance] tpFinite
open LeanK6.Flag
namespace Fold
variable {p : ℕ} [Fact p.Prime] {H : Type} [Ring H] [HopfAlgebra (Local p) H]
    {m : ℕ} {d : Fin m → ℕ} [∀ j, NeZero (d j)] {b : Basis (BlockIx d) (Local p) H}
    {hb : Fits b (matrixTable d)} {Sm : Type} {Λ : Labels Sm (LeanK6.Power.Half.Double.Letter.{0} (matrixTable d) (read b))} [Dominant b hb Λ] {M : Forgotten b hb Λ}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))} (R : M.Ribbon hs)
    {U V W Z P X D J Y : Letter.{0} (matrixTable d) (read b)}
local notation "K" => Local p
local notation "𝐆" => Dominant.word b hb Λ
local notation "𝒢" => (Dominant.form : Form b hb Λ (Dominant.word b hb Λ))
local notation "pr" => Letter.tensor b hb (read_valid b hb)
local notation "Q" => State.contra b hb hs P
local notation "pw" => Layout.power b hb hs P
local notation "xi₀" => Layout.xi b hb hs P
variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    {q : Matrix B P.V (Local p)} {g : Matrix P.V B (Local p)}
    (C : Action (matrixTable d) (Local p) B) (hq : State.good P.R C q) (hg : q * g = 1)
    (balls : ScalarBalls (ν p)) (full : Function.Surjective (ν p))
local notation "hr" => read_reverse b hb hs
local notation "hv" => read_valid b hb
local notation "P₁" => Layout.powerChart b hb hs P (site hg) (Cross.coord K P.V P.V)
local notation "joint" => Letter.R (State.contra b hb hs P)
variable {A T : Type} [AddCommGroup A] [Module (Local p) A] [AddCommGroup T] [Module (Local p) T]
    (M : Forgotten b hb Λ)
    (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
    (x : Form b hb Λ X) (p₀ : Form b hb Λ P) (y : Form b hb Λ Y)
    (a : A → Value) (d₀ : T → Value) (r : A →ₗ[Local p] T)
    (f : A → Matrix (P.V × P.V) Y.V (Local p))
    (g₀ : T → Matrix Unit Y.V (Local p))
local notation "unit₀" => Letter.empty b hb (read_valid b hb)
local notation "p₂" => pr P (State.contra b hb hs P)
local notation "ee" => Fintype.equivFin Y.V

theorem supply
    (pair : ∀ z, f z ∈ arrows Y.R (p₂).R ∧ M.rate y (p₀.tensor (p₀.dual hs)) (f z) = a z)
    (row : ∀ z, g₀ z ∈ arrows Y.R (unit₀).R ∧ M.rate y .unit (g₀ z) = d₀ z)
    (both : ∀ z k, ∃ v : ScalarFiber q,
      (∀ i j, Site.mat v i j = f z (i,j) k) ∧ Factors.ell q v = g₀ (r z) () k) :
    Nonempty (ScalarBend (M.aux hs x p₀) q a d₀ r) := by
  choose s h k using both
  let p : A → Fin (Fintype.card Y.V) → Matrix P.V P.V K :=
    fun z i => sample (s z ((ee).symm i))
  let t : T → Fin (Fintype.card Y.V) → K :=
    fun z i => (pointEval K) (pointRow ee (g₀ z) i)
  have ep (z) : Samples.pair ee (p z) = f z := pointPair_eq ee (f z) (s z) (h z)
  have et (z) : Samples.row ee (t z) = g₀ z := pointRow_eq ee (g₀ z)
  refine ⟨scalarMk (G := M.aux hs x p₀) (q := q) (a := a) (d := d₀) (r := r)
    (M.tag hs x p₀ y) (fun z i => s z ((ee).symm i)) (fun z i => pointRow ee (g₀ z) i)
    (fun z i => pointRow_at ee (g₀ (r z)) _ i (k z ((ee).symm i))) ?_ ?_ ?_ ?_ ?_⟩
  · intro z
    change Samples.pair ee (p z) ∈ arrows Y.R (p₂).R
    rw [ep]; exact (pair z).1
  · intro z
    change Samples.row ee (t z) ∈ arrows Y.R (unit₀).R
    rw [et]; exact (row z).1
  · exact M.rate_zero y .unit
  · intro z
    exact (congrArg (M.rate y (p₀.tensor (p₀.dual hs))) (ep z)).trans (pair z).2
  · intro z
    exact (congrArg (M.rate y .unit) (et z)).trans (row z).2
end Fold
end LeanK6.Power.Half.Double.Fus.Forgotten

end

noncomputable section
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Fus.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
open LeanK6.TraceBounds.Center
attribute [local instance] tpFinite
open LeanK6.Flag
namespace Fold
variable {p : ℕ} [Fact p.Prime] {H : Type} [Ring H] [HopfAlgebra (Local p) H]
    {m : ℕ} {d : Fin m → ℕ} [∀ j, NeZero (d j)] {b : Basis (BlockIx d) (Local p) H}
    {hb : Fits b (matrixTable d)} {Sm : Type} {Λ : Labels Sm (LeanK6.Power.Half.Double.Letter.{0} (matrixTable d) (read b))} [Dominant b hb Λ] {M : Forgotten b hb Λ}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))} (R : M.Ribbon hs)
    {U V W Z P X D J Y : Letter.{0} (matrixTable d) (read b)}
local notation "K" => Local p
local notation "𝐆" => Dominant.word b hb Λ
local notation "𝒢" => (Dominant.form : Form b hb Λ (Dominant.word b hb Λ))
local notation "pr" => Letter.tensor b hb (read_valid b hb)
local notation "Q" => State.contra b hb hs P
local notation "pw" => Layout.power b hb hs P
local notation "xi₀" => Layout.xi b hb hs P
variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    {q : Matrix B P.V (Local p)} {g : Matrix P.V B (Local p)}
    (C : Action (matrixTable d) (Local p) B) (hq : State.good P.R C q) (hg : q * g = 1)
    (balls : ScalarBalls (ν p)) (full : Function.Surjective (ν p))
local notation "hr" => read_reverse b hb hs
local notation "hv" => read_valid b hb
local notation "P₁" => Layout.powerChart b hb hs P (site hg) (Cross.coord K P.V P.V)
local notation "joint" => Letter.R (State.contra b hb hs P)
open LeanK6.Flag.TensorSlots.Regular.FusCover
open LeanK6.Flag.TensorCut
set_option synthInstance.maxSize 8192
variable (u : Form b hb Λ U) (v : Form b hb Λ V) (x : Form b hb Λ X) (p₀ : Form b hb Λ P)
local notation "unit₀" => Letter.empty b hb hv
local notation "idx" => (U.V × (Letter.V (Dominant.word b hb Λ))) × V.V
local notation "bay" => pr P Q
local notation "sin₀" => Site.sandwich (Z := Inclusion.U (site hg)) U.V V.V (Site.oneStep b P hg)
local notation "sout" => Site.sandwich (Z := Inclusion.U (site hg)) U.V V.V (Site.rowStep q)
local notation "label₀" => source hs u v
local notation "arr" => (U.V → K) ⊗[K] ((Inclusion.U (site hg)) ⊗[K] (V.V → K))
variable {A T : Type} [AddCommGroup A] [Module (Local p) A] [AddCommGroup T] [Module (Local p) T]

include R hq in
theorem mount (a : A → Value) (d₀ : T → Value) (r : A →ₗ[K] T)
    (f : A → (U.V × (P.V × P.V) × V.V → K))
    (g₀ : T → (U.V × Unit × V.V → K))
    (lo : ∀ z, M.alpha (u.tensor ((p₀.tensor (p₀.dual hs)).tensor v)) (f z) = a z)
    (hi : ∀ z, M.alpha (u.tensor (.tensor .unit v)) (g₀ z) = d₀ z)
    (both : ∀ z, ∃ y : arr, sin₀ y = f z ∧ sout y = g₀ (r z)) :
    Nonempty (ScalarBend (M.aux hs x p₀) q a d₀ r) := by
  apply supply M hs x p₀ label₀ a d₀ r (fun z => chart b hb Λ U bay V (f z))
    (fun z => chart b hb Λ U unit₀ V (g₀ z))
  · intro z
    obtain ⟨h,k⟩ := pricing R u v (p₀.tensor (p₀.dual hs)) (f z)
    exact ⟨h,k.trans (lo z)⟩
  · intro z
    obtain ⟨h,k⟩ := pricing R u v .unit (g₀ z)
    exact ⟨h,k.trans (hi z)⟩
  · intro z a₀
    obtain ⟨t,ht,kt⟩ := both z
    rw [← ht,← kt]
    exact pinpoint (hb := hb) (hs := hs) (U := U) (V := V) C hq hg t a₀

end Fold
end LeanK6.Power.Half.Double.Fus.Forgotten

end
