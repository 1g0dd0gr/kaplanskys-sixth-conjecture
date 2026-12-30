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
public import LeanK6.Divisibility.TraceEstimates.Coordinates
public import LeanK6.TensorNorms.FusionCategories.Application
public import LeanK6.Divisibility.TraceEstimates.Companion
public import LeanK6.Divisibility.ProductCategories.Tensor
public import LeanK6.Divisibility.TensorProducts.BasisIndex
public import LeanK6.Divisibility.ProductActions.Crossing

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility

open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.TraceBounds LeanK6.TraceBounds.Center
open LeanK6.TraceBounds.External LeanK6.TraceBounds.Stage
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace LeanK6.Statements.Lifting
open scoped Kronecker TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500

variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Ring H] [HopfAlgebra (Local p) H]
  [Fintype ι] [DecidableEq ι] {t : Table ι}
  {b : Basis ι (Local p) H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}

local notation "K" => Local p

/-- Lemma 6.1 in coordinates on all words. The chart γ realizes the simples
of the double. The ledger L bounds the simple blocks, the rows dual to
orthonormal columns, and the trace tests uniformly. The norm on each Hom is defined
by taking the limit of the fixed-basis coordinate minima on ordered powers. -/
theorem lemma_6_1_forms {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    {z : Slot (BlockIx d) → Local p} {G : Generators t (read b) (matrixTable d)}
    (γ : Block.Realizes.{0} G z) {N : ℕ} (Q : Central b hb N)
    (hQ : Q.Ribbon hs) (perfect : Central.Perfect b hb) :
    ∃ M : Forgotten b hb, Q.Controls M ∧ M.Ribbon hs := by
  obtain ⟨L⟩ := Q.ledger γ perfect
  let M : Forgotten b hb := {
    gauge := fun u v => coordCost Q γ u v
    norm := fun u v => by
      simp only [coordCost_eq L hQ]
      exact stable_mixed L hQ u v
    comp := fun u v w => by
      simp only [coordCost_eq L hQ]
      exact L.cost_comp hQ u v w
    tensor := fun u v w z => by
      simp only [coordCost_eq L hQ]
      exact L.cost_tensor hQ u v w z
    unit := by
      simp only [coordCost_eq L hQ]
      exact L.cost_unit hQ
    C := 99*L.C
    nonneg := by linarith only [L.pos]
    gap := fun u v => coordCost_gap L hQ u v }
  have ctrl : Q.Controls M := fun u v f => coordCost_central L hQ u v f
  exact ⟨M,ctrl,ctrl.ribbon hQ⟩

/-- The application of Lemma 6.1 to the product category in §7.1.
Cover.joint uses the external product of the central norms with the second
tensor order reversed. Carries gives the first inequality of (7.1) and
M.tensor gives the equality on ordinary morphisms. -/
theorem product_norms {E : Type} [Ring E] [HopfAlgebra (Local p) E]
    (be : Basis (ι × ι) (Local p) E) (hbe : Fits be (times t t))
    {he : read be = grid (read b) (cop (read b))} {N : ℕ}
    (Q : Central b hb N) (A : ∀ U : Letter.{0} (times t t) (read be), Cover hb hs he U)
    (hse : Function.Involutive (HopfAlgebra.antipode (Local p) (A := E)))
    (R : Q.Ribbon hs) {m : ℕ} {s : Fin m → ℕ} (e : E ≃ₐ[Local p] SplitAlg (Local p) s)
    (hdF : Statements.Fusion.Dominant (General.F (Local p) E) := General.dominant be hbe hse e) :
    ∃ M : Forgotten be hbe, M.Ribbon hse ∧ Cover.Carries be hbe Q A M ∧ General.Lifts hse M := by
  obtain ⟨n,d,hd,u,z,γ⟩ := Block.split.{0} b hb hs
  obtain ⟨n',d',hd',u',z',Γ⟩ := Block.split.{0} be hbe hse
  let rL := Cover.joint be hbe Q γ Γ A (ProductCenter.tensor_rule b hb hs be hbe he hse)
  have rL_struct : rL.Ribbon hse :=
    Cover.joint_ribbon be hbe Q γ Γ A hse R (ProductCenter.braid_rule b hb hs be hbe he hse)
  obtain ⟨M,above,lifts⟩ := General.apply_to_center hse (Simple.blocks _ Γ) rL rL_struct e hdF
  refine ⟨M,above.ribbon rL_struct,?_,lifts⟩
  intro U V x y c F h
  obtain ⟨hF,hc⟩ := ((Cover.assign be hbe A x).allows_iff Q
    (Cover.assign be hbe A y) c F).mp h
  exact ⟨hF.1,hc.trans (above x y ⟨F,hF⟩)⟩

section LiftArrow

variable {F H P B Y : Type} [Field F] [Ring H] [HopfAlgebra F H]
  (b : Basis ι F H) (hb : Fits b t)
  [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype Y] [DecidableEq Y] {D : Action t F P} {C : Action t F B} {Z : Action t F Y}

omit [DecidableEq B] [Nonempty B] [Fintype Y] [DecidableEq Y] in
/-- On a column y, id_P ⊗ q* acts by composition on the right by q. -/
theorem column_dual (q : Matrix B P F) (w : Matrix (P × B) Y F) (i j : P) (y : Y) :
    (((1 : Matrix P P F) ⊗ₖ qᵀ) * w) (i,j) y =
      ((Matrix.of fun a c => w (a,c) y) * q) i j := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,mul_comm]

omit [DecidableEq P] [Nonempty B] [Fintype Y] [DecidableEq Y] in
/-- On a column y, q ⊗ id acts by composition on the left by q. -/
theorem column_left (q : Matrix B P F) (w : Matrix (P × B) Y F) (i j : B) (y : Y) :
    ((q ⊗ₖ (1 : Matrix B B F)) * w) (i,j) y =
      (q * (Matrix.of fun a c => w (a,c) y)) i j := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

omit [Fintype B] [Nonempty B] [Fintype Y] [DecidableEq Y] in
theorem column_cup (a : Matrix Unit Y F) (i j : B) (y : Y) :
    (Duality.cup F B * a) (i,j) y = (a () y • (1 : Matrix B B F)) i j := by
  simp [Matrix.mul_apply,Matrix.one_apply,Duality.cup,Duality.cap]

/-- The morphism t₀ : Y → P B* of Proposition 7.1. Equivariance follows by cancellation
through the injective morphism id_P ⊗ q*. The right inverse g used in this
cancellation is a linear splitting. -/
theorem factor_arrow {q : Matrix B P F} (h : q ∈ arrows D C)
    (hq : Function.Surjective q.mulVecLin) {g : Matrix P B F} (hg : q * g = 1)
    (f : arrows Z (D.tensor (read_valid b hb) (dual b hb D)))
    (hT : LinearMap.range f.val.mulVecLin ≤ subT q) :
    ∃ w : arrows Z (D.tensor (read_valid b hb) (dual b hb C)),
      ((1 : Matrix P P F) ⊗ₖ qᵀ) * w.val = f.val ∧
      (q ⊗ₖ (1 : Matrix B B F)) * w.val = Duality.cup F B * ellBar hq f.val hT := by
  let z (y : Y) := induced f.val hT (Pi.single y 1)
  choose u hu hqu using fun y => factor_of_subT hq hg (z y)
  let w := Matrix.of fun (a : P × B) (y : Y) => u y a.1 a.2
  let e := (1 : Matrix P P F) ⊗ₖ qᵀ
  let l := (1 : Matrix P P F) ⊗ₖ gᵀ
  have he : e * w = f.val := by
    ext ⟨i,j⟩ y
    rw [column_dual]
    change (u y * q) i j = _
    rw [hu]
    change (f.val *ᵥ Pi.single y 1) (i,j) = _
    rw [Matrix.mulVec_single_one]
    rfl
  have inv : l * e = 1 := by
    unfold e l
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,← Matrix.transpose_mul,hg,
      Matrix.transpose_one,Matrix.one_kronecker_one]
  have hw : w ∈ arrows Z (D.tensor (read_valid b hb) (dual b hb C)) := by
    intro j
    have hj := arrows.tensor (read_valid b hb) (arrows.ident D) (dual_arrow b hb h) j
    have h' := f.property j
    rw [← he,← Matrix.mul_assoc _ e w,← hj,Matrix.mul_assoc,Matrix.mul_assoc _ _ w] at h'
    have h'' := congrArg (l * ·) h'
    rwa [← Matrix.mul_assoc l e,← Matrix.mul_assoc l e,inv,Matrix.one_mul,Matrix.one_mul] at h''
  refine ⟨⟨w,hw⟩,he,?_⟩
  ext ⟨i,j⟩ y
  rw [column_left,column_cup]
  exact congrFun (congrFun (hqu y) i) j

end LiftArrow

section Contraction

variable {X P Y : Letter.{0} t (read b)} {M : Forgotten b hb}
  {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- The trace calculation in the proof of Proposition 7.1. In the notation
of the paper A is the companion map M, q A = L (id ⊗ q), and f is t.
For a = ℓ ∘ t̄ this gives s(A) + s(t) ≤ s(ptr L) + s(a).

The factorization of the columns above gives t₀. Rectangular cyclicity
gives the trace identity without interchanging the tensor factors. -/
theorem contraction (R : M.Ribbon hs) (x : Form b hb X) (u : Form b hb P)
    (y : Form b hb Y) (C : Action t (Local p) B) (q : Matrix B P.V (Local p))
    (g : Matrix P.V B (Local p)) (L : X.V → Matrix B B (Local p))
    (A : Matrix P.V (X.V × P.V) (Local p))
    (h : q ∈ arrows P.R C) (hg : q * g = 1) (hq : Function.Surjective q.mulVecLin)
    (he : q * A = State.op L * ((1 : Matrix X.V X.V (Local p)) ⊗ₖ q))
    (hA : A ∈ arrows (X.R.tensor (read_valid b hb) P.R) P.R)
    (hL : (Matrix.of fun (_ : Unit) i => ptr L i) ∈
      arrows X.R (Letter.empty b hb (read_valid b hb)).R)
    (f : arrows Y.R (P.R.tensor (read_valid b hb) (dual b hb P.R)))
    (hT : LinearMap.range f.val.mulVecLin ≤ subT q) :
    M.gauge (x.tensor u) u ⟨A,hA⟩ + M.gauge y (u.tensor (u.dual hs)) f ≤
    M.gauge x .unit ⟨_,hL⟩ + M.gauge y .unit
      ⟨ellBar hq f.val hT,ellBar_arrow b hb hq h f.property hT⟩ := by
  let e := Fintype.equivFin Y.V
  obtain ⟨w,hw,hqw⟩ := factor_arrow b hb h hq hg f hT
  let t₀ (j : Fin (Fintype.card Y.V)) :=
    Matrix.of fun i k => w.val (i,k) (e.symm j)
  let a (j : Fin (Fintype.card Y.V)) := ellBar hq f.val hT () (e.symm j)
  have hqt₀ (j) : q * t₀ j = a j • (1 : Matrix B B K) := by
    ext i k
    have h := congrFun (congrFun hqw (i,k)) (e.symm j)
    rw [column_left,column_cup] at h
    exact h
  have ht : Forgotten.Samples.pair e (fun j => t₀ j * q) = f.val := by
    ext ⟨i,k⟩ l
    change (t₀ (e l) * q) i k = f.val (i,k) l
    unfold t₀
    rw [e.symm_apply_apply,← column_dual,hw]
  have ha : Forgotten.Samples.row e a = ellBar hq f.val hT := by
    ext _ j
    change a (e j) = _
    unfold a
    rw [e.symm_apply_apply]
  let Z := fun i : X.V => Matrix.of fun j k => A j (i,k)
  have htrace : close Z (fun j => t₀ j * q) = fun i j => ptr L i * a j :=
    close_eq Z L q t₀ a (Forgotten.Ribbon.along L q A he) hqt₀
  have hcap := R.cap_lower x u y Z hA (fun j => t₀ j * q)
    (by rw [ht]; exact f.property)
  have hrow := R.row_exact x y L hL a (by rw [ha]; exact ellBar_arrow b hb hq h f.property hT)
  rw [htrace,hrow,ht,ha,M.rate_of _ _ _ f.property,
    M.rate_of _ _ _ (ellBar_arrow b hb hq h f.property hT)] at hcap
  exact hcap

/-- Apply Lemma 6.2 to q before taking ε to zero. The strict inequality
implies finiteness of s(ℓ ∘ t̄), so cancellation is also valid when
the partial trace or the companion map is zero. -/
theorem closure_of_lemma_6_2 (R : M.Ribbon hs) (lifts : General.Lifts hs M) : Closure M := by
  intro X P x u B _ _ _ C q g L A r hq hg he hL hcost
  have onto : Function.Surjective q.mulVecLin := by
    intro v
    exact ⟨g *ᵥ v,by rw [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,hg,Matrix.one_mulVec]⟩
  obtain ⟨hA,hr⟩ := hcost
  refine ⟨hL,hr.trans (value_le_of_eps ?_)⟩
  intro ε hε
  obtain ⟨Y,y,f,hT,hlt⟩ := lifts u C q hq onto ε hε
  have hcap := contraction R x u y C q g L A hq hg onto he hA hL f hT
  let a := (⟨ellBar onto f.val hT,ellBar_arrow b hb onto hq f.property hT⟩ :
    arrows Y.R (Letter.empty b hb (read_valid b hb)).R)
  have ha : a ≠ 0 := fun hz => ne_top_of_lt hlt (((M.norm y .unit).top a).mpr hz)
  apply (WithTop.add_le_add_iff_right (mt ((M.norm y .unit).top a).mp ha)).mp
  exact (add_le_add le_rfl hlt.le).trans ((add_assoc ..).symm.trans_le
    ((add_le_add hcap le_rfl).trans_eq (add_right_comm _ _ _)))

/-- Relabel the pairs of matrix units in H ⊗ Hᶜᵒᵖ by the ordinary
matrix units of the product blocks, and apply the preceding argument. -/
theorem product_closure {m : ℕ} {d : Fin m → ℕ} [∀ i, NeZero (d i)]
    {be : Basis (BlockIx d × BlockIx d) (Local p) H}
    {hbe : Fits be (times (matrixTable d) (matrixTable d))}
    {M : Forgotten be hbe} (R : M.Ribbon hs) : Closure M := by
  have eq : (be.reindex (cellEquiv d).symm).reindex (cellEquiv d) = be := by
    ext i
    simp only [Basis.reindex_apply,Equiv.symm_symm,Equiv.apply_symm_apply]
  intro X P x u
  exact Index.transfer (reindex_fits d be hbe) (cellEquiv d)
    (fun _ r => closure_of_lemma_6_2 r (fun {_} u => lemma_6_2_forms r u)) eq M R x u

end Contraction

section Partial

/-- Each iterate L^[n] ∘ (id ⊗ q) is a morphism even though B need
not itself be a word. -/
theorem iterate_arrow (X W : Tag b hb) {B : Type} [Fintype B] [DecidableEq B]
    (C : Action t (Local p) B) (L : X.V → Matrix B B (Local p))
    (q : Matrix B W.V (Local p))
    (hL : State.good (X.act.tensor (read_valid b hb) C) C (State.op L))
    (hq : State.good W.act C q) (n : ℕ) :
    step X W (State.op L) q n ∈ arrows (seq X W n).act C := by
  induction n with
  | zero => exact hq
  | succ n ih => exact arrows.comp hL (arrows.tensor (read_valid b hb) (arrows.ident X.act) ih)

/-- Proposition 7.1 in the category E, for each m = n + 1. On the
direct sum P of m summands, compare the shift A with the partial
trace. The comparison handles s(Aₘ) = ∞ by allowing arbitrary ν(k). -/
theorem proposition_7_1_of_closure {M : Forgotten b hb} (R : M.Ribbon hs)
    (close : Closure M) (X W : Tag b hb)
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (C : Action t (Local p) B)
    (L : X.V → Matrix B B (Local p))
    (q : Matrix B W.V (Local p)) (i : Matrix W.V B (Local p))
    (hL : State.good (X.act.tensor (read_valid b hb) C) C (State.op L))
    (hq : State.good W.act C q) (hi : State.good C W.act i) (hqi : q * i = 1) (n : ℕ) :
    M.gauge (X.prod (seq X W n)).form W.form
      ⟨i * front X W (State.op L) q n,arrows.comp hi (iterate_arrow X W C L q hL hq (n+1))⟩ ≤
    (n+1) • M.gauge X.form (Tag.unit b hb).form
      ⟨_,Statements.ptr_arrow b hb hs L hL⟩ := by
  apply finite_compare
  intro r hr
  obtain ⟨k,hk⟩ := ν_surjective p r
  have nz : k ≠ 0 := by
    intro h
    rw [h,AddValuation.map_zero] at hk
    exact WithTop.coe_ne_top hk.symm
  rw [← hk] at hr ⊢
  obtain ⟨P,o,g,A,ho,hg,e,hM⟩ := companion R X W C (State.op L) q i k nz n hqi
    (iterate_arrow X W C L q hL hq)
    ⟨arrows.comp hi (iterate_arrow X W C L q hL hq (n+1)),hr⟩
  exact (close X.form P.form C o g L A (ν p k)
    ho hg e (Statements.ptr_arrow b hb hs L hL) hM).choose_spec

theorem proposition_7_1 {M : Forgotten b hb} (R : M.Ribbon hs)
    (lifts : General.Lifts hs M) (X W : Tag b hb)
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (C : Action t (Local p) B)
    (L : X.V → Matrix B B (Local p))
    (q : Matrix B W.V (Local p)) (i : Matrix W.V B (Local p))
    (hL : State.good (X.act.tensor (read_valid b hb) C) C (State.op L))
    (hq : State.good W.act C q) (hi : State.good C W.act i) (hqi : q * i = 1) (n : ℕ) :
    M.gauge (X.prod (seq X W n)).form W.form
      ⟨i * front X W (State.op L) q n,arrows.comp hi (iterate_arrow X W C L q hL hq (n+1))⟩ ≤
    (n+1) • M.gauge X.form (Tag.unit b hb).form
      ⟨_,Statements.ptr_arrow b hb hs L hL⟩ :=
  proposition_7_1_of_closure R (closure_of_lemma_6_2 R lifts) X W C L q i hL hq hi hqi n

theorem proposition_7_1_for_any_product_norm {m : ℕ} {d : Fin m → ℕ} [∀ i, NeZero (d i)]
    {be : Basis (BlockIx d × BlockIx d) (Local p) H}
    {hbe : Fits be (times (matrixTable d) (matrixTable d))}
    {M : Forgotten be hbe} (R : M.Ribbon hs) (X W : Tag be hbe)
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (C : Action (times (matrixTable d) (matrixTable d)) (Local p) B)
    (L : X.V → Matrix B B (Local p))
    (q : Matrix B W.V (Local p)) (i : Matrix W.V B (Local p))
    (hL : State.good (X.act.tensor (read_valid be hbe) C) C (State.op L))
    (hq : State.good W.act C q) (hi : State.good C W.act i) (hqi : q * i = 1) (n : ℕ) :
    M.gauge (X.prod (seq X W n)).form W.form
      ⟨i * front X W (State.op L) q n,arrows.comp hi (iterate_arrow X W C L q hL hq (n+1))⟩ ≤
    (n+1) • M.gauge X.form (Tag.unit be hbe).form
      ⟨_,Statements.ptr_arrow be hbe hs L hL⟩ :=
  proposition_7_1_of_closure R (product_closure R) X W C L q i hL hq hi hqi n

end Partial

/-- The conclusions from §6 needed on the product category. One system of
norms controls all morphisms lifted from the center and supplies (6.2). -/
def ProductNorms : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {H ι : Type} [Ring H] [HopfAlgebra (Local p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι}
    {b : Basis ι (Local p) H} {hb : Fits b t}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
    {E : Type} [Ring E] [HopfAlgebra (Local p) E]
    (be : Basis (ι × ι) (Local p) E) (hbe : Fits be (times t t))
    {he : read be = grid (read b) (cop (read b))} {N : ℕ}
    (Q : Central b hb N) (A : ∀ U : Letter.{0} (times t t) (read be), Cover hb hs he U)
    (hse : Function.Involutive (HopfAlgebra.antipode (Local p) (A := E)))
    (_R : Q.Ribbon hs) {m : ℕ} {s : Fin m → ℕ} (_e : E ≃ₐ[Local p] SplitAlg (Local p) s)
    (_hdF : Statements.Fusion.Dominant (General.F (Local p) E)),
    ∃ M : Forgotten be hbe, M.Ribbon hse ∧ Cover.Carries be hbe Q A M ∧ General.Lifts hse M

/-- Proposition 7.1 with the lifts of Lemma 6.2 for the chosen norm. -/
def IterateEstimate : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {H ι : Type} [Ring H] [HopfAlgebra (Local p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι}
    {b : Basis ι (Local p) H} {hb : Fits b t}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
    {M : Forgotten b hb} (_R : M.Ribbon hs) (_lifts : General.Lifts hs M) (X W : Tag b hb)
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (C : Action t (Local p) B)
    (L : X.V → Matrix B B (Local p))
    (q : Matrix B W.V (Local p)) (i : Matrix W.V B (Local p))
    (hL : State.good (X.act.tensor (read_valid b hb) C) C (State.op L))
    (hq : State.good W.act C q) (hi : State.good C W.act i) (_hqi : q * i = 1) (n : ℕ),
    M.gauge (X.prod (seq X W n)).form W.form
      ⟨i * front X W (State.op L) q n,arrows.comp hi (iterate_arrow X W C L q hL hq (n+1))⟩ ≤
    (n+1) • M.gauge X.form (Tag.unit b hb).form
      ⟨_,Statements.ptr_arrow b hb hs L hL⟩

theorem Argument.products : ProductNorms := by
  exact @product_norms

end LeanK6.Divisibility
