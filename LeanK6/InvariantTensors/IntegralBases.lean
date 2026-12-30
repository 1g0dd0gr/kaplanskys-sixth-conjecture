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

public import LeanK6.TensorNorms.TensorWords.Forget
public import LeanK6.TensorNorms.Filtrations.Partial
public import LeanK6.TensorNorms.Filtrations.Lifting
public import LeanK6.TensorNorms.CompatibleBases.Simultaneous
public import LeanK6.TensorNorms.TensorWords.StructuralMorphisms
public import LeanK6.Divisibility.ProductActions.Crossing
public import LeanK6.Divisibility.TensorProducts.BasisIndex
public import LeanK6.TensorNorms.Lifting
public import LeanK6.TensorNorms.SimultaneousBounds.Structural
public import LeanK6.InvariantTensors.TensorLattice.Words.Normalization

@[expose] public section

/-!
# Lemma 5.4

L = `Local p` is the algebraically closed, spherically complete field of Lemma 5.4, with
valuation ν p onto ℝ ∪ {∞}. H is a semisimple Hopf algebra over L with coordinates b.
An object of K = Rep D(H) in coordinates is a `Letter`, `Form` records how it is
written as a word, `Maps U V` = Hom_K(U,V) and `arrows U.R V.R` = Hom_C(FU,FV).
-/
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 5000

namespace LeanK6.Statements
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.TraceBounds LeanK6.TraceBounds.Center
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.TraceBounds.Stage LeanK6.PartialTrace
open scoped Kronecker TensorProduct

variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Ring H] [HopfAlgebra (Local p) H]
  [Fintype ι] [DecidableEq ι] {t : Table ι}

variable {b : Basis ι (Local p) H} {hb : Fits b t}

open LeanK6.Exhaust LeanK6.Ribbon in
/-- The space of morphisms between two words in the chosen simple objects Λ, with a basis. -/
def WordColor {S J : Type} [Ring J] [HopfAlgebra (PadicAlgCl p) J]
    {a : Basis ι (PadicAlgCl p) J} {ha : Fits a t}
    (hsa : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := J)))
    (Λ : S → Letter.{0} t (read a)) (c : Color a ha) : Prop :=
  ∃ (u v : W S) (n : ℕ) (B : Basis (Fin n) (PadicAlgCl p)
    (Maps (W.obj hsa Λ ha u) (W.obj hsa Λ ha v))),
    c = color (W.form hsa Λ ha u) (W.form hsa Λ ha v) B

open LeanK6.Exhaust LeanK6.Ribbon LeanK6.Divisibility.SimpleWords in
def ElementaryColor {S J : Type} [Ring J] [HopfAlgebra (PadicAlgCl p) J]
    {a : Basis ι (PadicAlgCl p) J} {ha : Fits a t}
    (hsa : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := J)))
    (Λ : S → Letter.{0} t (read a)) (c : Color a ha) : Prop :=
  ∃ (u v : Plain S) (n : ℕ) (B : Basis (Fin n) (PadicAlgCl p)
    (Maps (W.obj hsa Λ ha u.val) (W.obj hsa Λ ha v.val))),
    c = color (W.form hsa Λ ha u.val) (W.form hsa Λ ha v.val) B

open LeanK6.IntegralTensors.Orbit in
/-- For each finite subsystem over the closure of ℚ_p there exist bases in which the
structural tensors, the trace pairing P and N² P⁻¹ are integral. The finite subsystem
is given by finitely many morphism spaces L between words in the chosen simple objects Λ
and finitely many tensors x between them, and the change of bases by an invertible matrix g on each of the spaces. -/
def FiniteOn {J : Type} [Ring J] [HopfAlgebra (PadicAlgCl p) J]
    {a : Basis ι (PadicAlgCl p) J} {ha : Fits a t}
    (hsa : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := J))) (N : ℕ)
    (P : LeanK6.Ribbon.Color a ha → Prop) : Prop :=
  ∀ {A E : Type} [Fintype A] [Fintype E] (L : A → LeanK6.Ribbon.Color a ha)
    (_ : ∀ i, P (L i)) (s t : E → List A)
    (x : Coefficient (fun i => (L i).d) s t → PadicAlgCl p), LeanK6.Ribbon.System hsa N L s t x →
    ∃ g : GaugeIndex (fun i => (L i).d) → PadicAlgCl p, IsGauge (fun i => (L i).d) g ∧
      ∀ y, transformed (fun i => (L i).d) s t x g y ∈ integers p

def FiniteBases {J : Type} [Ring J] [HopfAlgebra (PadicAlgCl p) J]
    {a : Basis ι (PadicAlgCl p) J} {ha : Fits a t}
    (hsa : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := J))) (N : ℕ)
    {S : Type} (Λ : S → Letter.{0} t (read a)) : Prop :=
  FiniteOn (ha := ha) hsa N (WordColor hsa Λ)

def ElementaryBases {J : Type} [Ring J] [HopfAlgebra (PadicAlgCl p) J]
    {a : Basis ι (PadicAlgCl p) J} {ha : Fits a t}
    (hsa : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := J))) (N : ℕ)
    {S : Type} (Λ : S → Letter.{0} t (read a)) : Prop :=
  FiniteOn (ha := ha) hsa N (ElementaryColor hsa Λ)

section Limit
open LeanK6.Exhaust LeanK6.Simple LeanK6.Ribbon LeanK6.IntegralTensors.Orbit

variable {J : Type} [Ring J] [HopfAlgebra (PadicAlgCl p) J]
  {a : Basis ι (PadicAlgCl p) J} {ha : Fits a t}
  {hsa : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := J))} {N : ℕ}
  {S : Type} {Λ : S → Letter.{0} t (read a)}

theorem FiniteBases.elementary (h : FiniteBases (ha := ha) hsa N Λ) :
    ElementaryBases (ha := ha) hsa N Λ := by
  intro A E _ _ L hL s r x hsys
  refine h L (fun i => ?_) s r x hsys
  obtain ⟨u,v,n,B,hc⟩ := hL i
  exact ⟨u.val,v.val,n,B,hc⟩

/-- The given bases of a finite subsystem, for finitely many of the countably many
operations. -/
theorem FiniteOn.realize {P : Color a ha → Prop} (h : FiniteOn hsa N P) {I : Type}
    {C : I → Color a ha} (hC : ∀ i, P (C i)) (S : Finset I) {E : Type} [Fintype E] (q : E → Port hsa N C S) :
    ∃ g, ∀ j, (q j).Integral g := by
  let L : S → Color a ha := fun i => C i.val
  let s := fun j => (q j).src
  let r := fun j => (q j).tgt
  let d := fun i : S => dim C i.val
  let x : Coefficient d s r → PadicAlgCl p := fun x => (q x.1).coef x.2.1 x.2.2
  obtain ⟨u,hu,hi⟩ := h L (fun i => hC i.val) s r x (fun j => (q j).valid)
  obtain ⟨g,hg⟩ := extend (dim C) S u hu
  refine ⟨g,fun j => ?_⟩
  unfold Port.Integral
  dsimp only
  rw [hg]
  intro y z
  have he := congrArg (fun M => M y z) (transformed_layer d s r x u j)
  exact he ▸ hi ⟨j,y,z⟩

theorem FiniteBases.realize (h : FiniteBases (ha := ha) hsa N Λ) {I : Type}
    {C : I → Color a ha} (hC : ∀ i, WordColor hsa Λ (C i)) (S : Finset I) {E : Type} [Fintype E] (q : E → Port hsa N C S) :
    ∃ g, ∀ j, (q j).Integral g :=
  FiniteOn.realize h hC S q

open LeanK6.Divisibility

/-- An increasing exhaustion of the operations by finite systems, with the given bases for
each of them. Each operation is integral from some stage on. -/
theorem ElementaryBases.stages [Fintype S] [DecidableEq S] (T : Data a ha hsa S)
    (h : ElementaryBases (ha := ha) hsa N T.L) :
    ∃ G, ∀ z, T.Good N (SimpleWords.raised T z G) := by
  classical
  refine ByStages.obtain_sequence (SimpleWords.good_byStages T N) fun E _ r hr => ?_
  unfold SimpleWords.tasks tests at hr
  simp only [Set.mem_ofPred_eq] at hr
  choose S hs' using hr
  let U := Finset.univ.biUnion S
  have he (j : E) : S j ⊆ U :=
    fun i hi => Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hi⟩
  choose q hq using fun j => hs' j U (he j)
  obtain ⟨g,hg⟩ := FiniteOn.realize h (C := SimpleWords.colors T) (fun i => ⟨i.1,i.2,_,_,rfl⟩) U q
  exact ⟨g,fun j => hq j g (hg j)⟩

theorem FiniteBases.stages [Fintype S] [DecidableEq S] (T : Data a ha hsa S)
    (h : FiniteBases (ha := ha) hsa N T.L) : ∃ G, T.Good N G := by
  obtain ⟨G,hG⟩ := ElementaryBases.stages T h.elementary
  exact ⟨_,hG 1⟩

/-- The limit of the structure constants in the given bases. The entries are bounded and
the limit lies in the closed orbit of the original structure. -/
theorem ElementaryBases.limit [Fintype S] [DecidableEq S] (T : Data a ha hsa S)
    (h : ElementaryBases (ha := ha) hsa N T.L) (hN : N ≠ 0) : Nonempty (T.Model N) := by
  obtain ⟨G,hG⟩ := ElementaryBases.stages T h
  obtain ⟨z,D,hz⟩ := SimpleWords.normalized T G hG hN
  let F := SimpleWords.raised T z G
  obtain ⟨g,hg,y,hd,hl⟩ := T.native_limit_display T.displays
    (Simple.Data.bounded_entries D hN hz)
    (fun n => ⟨_,T.gauge_valid (SimpleWords.trivalent T F n),by
      rw [← SimpleWords.selected_one]
      rfl⟩)
  exact ⟨⟨hN,F,D,1,hz,g,hg,y,hd,hl⟩⟩

theorem FiniteBases.limit [Fintype S] [DecidableEq S] (T : Data a ha hsa S)
    (h : FiniteBases (ha := ha) hsa N T.L) (hN : N ≠ 0) : Nonempty (T.Model N) :=
  ElementaryBases.limit T h.elementary hN

end Limit

open LeanK6.Divisibility in
/-- **Lemma 5.4.** Let Λ be a complete set of representatives of the simple objects of K,
with the unit object among them. Suppose that for each finite subsystem, whose morphism
spaces are taken between words in Λ, there exist bases in which the
structural tensors, the trace pairing P and N² P⁻¹ are integral. Then the extension
L = `Local p` of the closure of ℚ_p is algebraically closed and spherically complete with
value group ℝ, its valuation extends the given one, and there exist additive norms r on
all the morphism spaces over L such that the structural maps are integral (`Ribbon`, and
superadditivity for composition and tensor product) and 0 ≤ r^# − r ≤ ν(N²) = 2ν(N).
The norms are the limits of the coordinate norms in the given bases. -/
theorem lemma_5_4_of_elementary {J : Type} [Ring J] [HopfAlgebra (PadicAlgCl p) J]
    (a : Basis ι (PadicAlgCl p) J) (ha : Fits a t)
    (hsa : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := J)))
    (b : Basis ι (Local p) H) (hb : Fits b t)
    (hsb : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
    (h : base (PadicAlgCl p) ∘ read a = read b) (N : ℕ) (hN : N ≠ 0)
    {n : ℕ} (Λ : Fin n → Letter.{0} t (read a)) (hΛ : LeanK6.Simple.Family Λ)
    (e : Fin n) (he : Λ e = LeanK6.Simple.unit a ha)
    (hbases : ElementaryBases (ha := ha) hsa N Λ) :
    IsAlgClosed (Local p) ∧
    (∀ {I : Type} (x : I → Local p) (r : I → ℝ),
      (∀ i j, {y | (r i : WithTop ℝ) ≤ ν p (y - x i)} ⊆ {y | (r j : WithTop ℝ) ≤ ν p (y - x j)} ∨
        {y | (r j : WithTop ℝ) ≤ ν p (y - x j)} ⊆ {y | (r i : WithTop ℝ) ≤ ν p (y - x i)}) →
      ∃ y, ∀ i, (r i : WithTop ℝ) ≤ ν p (y - x i)) ∧
    (∀ r : ℝ, ∃ x : Local p, x ≠ 0 ∧ ν p x = r) ∧
    (∀ x : PadicAlgCl p, ν p (base (PadicAlgCl p) x) = localValue p x) ∧
    ν p ((N : Local p)^2) = ν p (N : Local p) + ν p (N : Local p) ∧
    ∃ r : SimpleWords.NormFamily b hb, SimpleWords.Structural hsb N r := by
  refine ⟨inferInstance,fun x r => local_nested p x r,all_real_values p,ν_base p,
    LeanK6.AllWords.trace_gap_exponent p N,?_⟩
  suffices hw : LeanK6.AllWords.Witness hb hsb h N by
    obtain ⟨Q,R⟩ := LeanK6.AllWords.central_of_witness (h := h) ha hw
    exact ⟨Q.r,(SimpleWords.simultaneous Q R).structural⟩
  let T : LeanK6.Simple.Data a ha hsa (Fin n) := ⟨LeanK6.AllWords.legal a ha hsa,Λ,hΛ,e,he,
    fun x y => Classical.choice (hΛ.split _)⟩
  obtain ⟨A⟩ := ElementaryBases.limit T hbases hN
  obtain ⟨B⟩ := A.fitted_of_bound h (LeanK6.AllWords.legal b hb hsb)
    (LeanK6.Simple.Data.controlled_all A.good A.hN A.weights)
  exact ⟨n,T.L,T.family,B.system A.good A.hN,B.ribbon A.good A.hN⟩

theorem lemma_5_4 {J : Type} [Ring J] [HopfAlgebra (PadicAlgCl p) J]
    (a : Basis ι (PadicAlgCl p) J) (ha : Fits a t)
    (hsa : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := J)))
    (b : Basis ι (Local p) H) (hb : Fits b t)
    (hsb : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
    (h : base (PadicAlgCl p) ∘ read a = read b) (N : ℕ) (hN : N ≠ 0)
    {n : ℕ} (Λ : Fin n → Letter.{0} t (read a)) (hΛ : LeanK6.Simple.Family Λ)
    (e : Fin n) (he : Λ e = LeanK6.Simple.unit a ha)
    (hbases : FiniteBases (ha := ha) hsa N Λ) :
    IsAlgClosed (Local p) ∧
    (∀ {I : Type} (x : I → Local p) (r : I → ℝ),
      (∀ i j, {y | (r i : WithTop ℝ) ≤ ν p (y - x i)} ⊆ {y | (r j : WithTop ℝ) ≤ ν p (y - x j)} ∨
        {y | (r j : WithTop ℝ) ≤ ν p (y - x j)} ⊆ {y | (r i : WithTop ℝ) ≤ ν p (y - x i)}) →
      ∃ y, ∀ i, (r i : WithTop ℝ) ≤ ν p (y - x i)) ∧
    (∀ r : ℝ, ∃ x : Local p, x ≠ 0 ∧ ν p x = r) ∧
    (∀ x : PadicAlgCl p, ν p (base (PadicAlgCl p) x) = localValue p x) ∧
    ν p ((N : Local p)^2) = ν p (N : Local p) + ν p (N : Local p) ∧
    ∃ r : Central b hb N, r.Ribbon hsb := by
  obtain ⟨hc,hn,hv,hv',hg,r,A⟩ :=
    lemma_5_4_of_elementary a ha hsa b hb hsb h N hN Λ hΛ e he hbases.elementary
  exact ⟨hc,hn,hv,hv',hg,A.central,A.ribbon⟩

/-- A uniform bound c₀ is at most ν((p^k)²) for some k. -/
theorem exists_power (p : ℕ) [Fact p.Prime] (c₀ : ℝ) :
    ∃ k : ℕ, (c₀ : WithTop ℝ) ≤ ν p (((p^k : ℕ) : Local p)^2) := by
  obtain ⟨k,hk⟩ := exists_nat_ge c₀
  refine ⟨k,?_⟩
  rw [Nat.cast_pow,← pow_mul,AddValuation.map_pow,ν_prime]
  have h : ((k * 2) • (1 : WithTop ℝ)) = (((k * 2 : ℕ) : ℝ) : WithTop ℝ) := by
    rw [nsmul_one]; rfl
  rw [h]
  refine WithTop.coe_le_coe.mpr (hk.trans ?_)
  push_cast
  linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]

section Trace
variable {K G : Type} [Field K] [Ring G] [HopfAlgebra K G] (a : Basis ι K G) (ha : Fits a t)
  (hg : Function.Involutive (HopfAlgebra.antipode K (A := G)))

omit [DecidableEq ι] in
theorem sum_rotate {M : Type} [AddCommMonoid M] (f : ι → ι → ι → ι → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ b, ∑ a, f a b c d := by
  have h : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ z : ι × ι, ∑ w : ι × ι, f z.1 z.2 w.1 w.2 := by
    simp only [Fintype.sum_prod_type]
  rw [h,Finset.sum_comm]
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

include hg in
/-- ptr_B L = ev_B ∘ (L ⊗ id) ∘ (id ⊗ coev_B) : X → 1 is a morphism, since S² = 1. -/
theorem ptr_arrow {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    {A : Action t K X} {C : Action t K B} (F : X → Matrix B B K)
    (hF : State.good (A.tensor (read_valid a ha) C) C (State.op F)) :
    State.good A (Double.Letter.empty a ha (read_valid a ha)).R
      (Matrix.of fun (_ : Unit) x => ptr F x) := by
  have hv := read_valid a ha
  let P (k : ι) (x : X) : Matrix B B K := ∑ y, A.mat k y x • F y
  let r (k : ι) : Matrix B B K := rev C (antipode (read a)) k
  have key (k : ι) (x : X) : ∑ u, ∑ e, comul (read a) k u e • (P u x * C.mat e) =
      C.mat k * F x := by
    ext i j
    have h := congrFun (congrFun (hF k) i) (x,j)
    refine Eq.trans ?_ (h.trans ?_)
    · simp only [Action.tensor,combine_apply,Matrix.mul_sum,Matrix.mul_smul,Matrix.sum_apply,
        Matrix.smul_apply,smul_eq_mul]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun e _ => ?_
      congr 1
      simp only [P,Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
        Fintype.sum_prod_type,State.op,Matrix.of_apply,Matrix.kronecker_apply,Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · simp only [Matrix.mul_apply,State.op,Matrix.of_apply]
  have expand (k : ι) (x : X) :
      ∑ u, ∑ f, comul (read a) k u f • (C.mat u * F x * r f) = P k x := by
    have right (v : ι) : ∑ e, ∑ f, comul (read a) v e f • (C.mat e * r f) =
        counit (read a) v • 1 := Duality.cancelR hv C v
    calc
      _ = ∑ u, ∑ f, ∑ c, ∑ e, (comul (read a) k u f * comul (read a) u c e) •
          (P c x * (C.mat e * r f)) := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun f _ => ?_
        rw [← key]
        simp only [Finset.sum_mul,Matrix.smul_mul,Finset.smul_sum,smul_smul,
          Matrix.mul_assoc]
      _ = ∑ c, ∑ e, ∑ f, ∑ v, (comul (read a) k c v * comul (read a) v e f) •
          (P c x * (C.mat e * r f)) := by
        rw [sum_rotate]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ =>
          Finset.sum_congr rfl fun f _ => ?_
        rw [← Finset.sum_smul,← Finset.sum_smul,hv.2.2.2.2.1 k c e f]
      _ = ∑ c, ∑ v, comul (read a) k c v • (P c x * (counit (read a) v • 1)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [← right,Matrix.mul_sum,Matrix.mul_smul,Finset.smul_sum,smul_smul]
        exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
      _ = _ := by
        have h (c : ι) : ∑ v, comul (read a) k c v • (P c x * (counit (read a) v • 1)) =
            ((if k = c then 1 else 0 : ℕ) : K) • P c x := by
          rw [← hv.2.2.2.2.2.2.1 k c,Finset.sum_smul]
          exact Finset.sum_congr rfl fun v _ => by
            rw [Matrix.mul_smul,Matrix.mul_one,smul_smul]
        simp only [h]
        rw [Finset.sum_eq_single k (fun c _ hc => by
          rw [ite_eq_right (fun h => hc h.symm),Nat.cast_zero,zero_smul]) (by simp)]
        simp
  intro k
  ext u x
  have hu : (Double.Letter.empty a ha (read_valid a ha)).R.mat k =
      counit (read a) k • (1 : Matrix Unit Unit K) := rfl
  rw [hu,Matrix.smul_mul,Matrix.one_mul]
  have left := cancel C (read_reverse a ha hg) k
  calc
    _ = Matrix.trace (P k x) := by
      simp only [P,Matrix.mul_apply,Matrix.of_apply,ptr,Matrix.trace_sum,Matrix.trace_smul,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = Matrix.trace (F x * ∑ f, ∑ u, comul (read a) k u f • (r f * C.mat u)) := by
      rw [← expand,Finset.sum_comm]
      simp only [Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul]
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun u _ => ?_
      rw [Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc]
    _ = _ := by
      rw [left,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul]; rfl
end Trace

end LeanK6.Statements
