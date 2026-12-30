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

public import LeanK6.TensorNorms.Filtrations.Entry
public import LeanK6.TensorNorms.FusionNorms.Successor

@[expose] public section

/-!
# The two nested subspaces and bounds on their projections in K
-/

attribute [local implicit_reducible]
  LeanK6.Power.Half.Double.Letter.tensor
  LeanK6.Flag.TensorSlots.State.contra
  LeanK6.Flag.TensorSlots.Layout.xi
  LeanK6.Flag.TensorSlots.Layout.power
  LeanK6.Flag.TensorSlots.State.sumWord

noncomputable section
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Fus.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
open LeanK6.Flag.TensorSlots.Regular.Channels LeanK6.TraceBounds.Center
attribute [local instance] tpFinite
namespace Ribbon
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


def input (n : ℕ) (i : Fin n) : ((site hg).power i.val).V →ₗ[K] ((xi₀ n).V → K) :=
  (insertCell (fun j : Fin n => pw j.val) i).mulVecLin.comp (P₁ i.val).toLinearMap

def body (J : Letter.{0} (matrixTable d) (read b)) (n i : ℕ) :
    (P.V → K) ⊗[K] (((site hg).power i).V ⊗[K] (J.V → K)) →ₗ[K]
      ((J.V × P.V × (xi₀ n).V) → K) :=
  if h : i < n then Site.rear J.A hr (Q).R (xi₀ n).R hv LinearMap.id
      (input (hs := hs) (hb := hb) (P := P) hg n ⟨i,h⟩) else 0

omit [∀ j, NeZero (d j)] in
theorem body_inj (J : Letter.{0} (matrixTable d) (read b)) (n i : ℕ) (hi : i < n) :
    Function.Injective (body (hs := hs) (hb := hb) (P := P) hg J n i) := by
  rw [body,dite_eq_left hi]
  apply Site.rear_inj _ _ _ _ _ _ _ Function.injective_id
  exact (Site.cell_inj _ _).comp (P₁ i).injective

omit [∀ j, NeZero (d j)] in
theorem arm_eq (J : Letter.{0} (matrixTable d) (read b)) (n i : ℕ) (hi : i < n) :
    (body (hs := hs) (hb := hb) (P := P) hg J n i).comp (arm (J.V → K) hg i) =
      Site.rear J.A hr (Q).R (xi₀ n).R hv LinearMap.id
        ((insertCell (fun j : Fin n => pw j.val) ⟨i,hi⟩).mulVecLin.comp (Site.embed b hb hs P hg i)) := by
  rw [body,dite_eq_left hi,arm,Site.rear_shift]
  rfl

omit [∀ j, NeZero (d j)] [Nonempty B] in
theorem dual_inj (q : Matrix B P.V K) (g : Matrix P.V B K) (h : q * g = 1) :
    Function.Injective qᵀ.mulVecLin := by
  have eq : gᵀ.mulVecLin.comp qᵀ.mulVecLin = LinearMap.id := by
    rw [← Matrix.mulVecLin_mul,← Matrix.transpose_mul,h,Matrix.transpose_one,Matrix.mulVecLin_one]
  exact Function.LeftInverse.injective (g := gᵀ.mulVecLin) fun x => LinearMap.congr_fun eq x

include R hq balls full in
theorem usable (u : Form b hb Λ P) (n : ℕ) (i : Fin n)
    {V : Type} [AddCommGroup V] [Module (Local p) V] (j : V →ₗ[K] (P.V → K))
    (hj : Function.Injective j) (h : Site.Stable (Q).R j) :
    Site.Admissible ((Q).R.tensor hv (xi₀ n).R) (Site.boxed j
      ((insertCell (fun k : Fin n => pw k.val) i).mulVecLin.comp (Site.embed b hb hs P hg i.val))) := by
  refine R.admits balls full ((u.dual hs).tensor (xi hs u n)) _ ?_ ?_
  · refine (Cross.coord K P.V (xi₀ n).V).injective.comp (f := TensorProduct.map j _) ?_
    exact tensor_inj hj ((Site.cell_inj _ _).comp (Site.mono b hb hs P hg i.val))
  · exact h.tensor (R.power_stable C hq hg u n i) hv

include R balls full in
theorem full_usable (u : Form b hb Λ P) (n : ℕ) (i : Fin n)
    {V : Type} [AddCommGroup V] [Module (Local p) V] (j : V →ₗ[K] (P.V → K))
    (hj : Function.Injective j) (h : Site.Stable (Q).R j) :
    Site.Admissible ((Q).R.tensor hv (xi₀ n).R) (Site.boxed j
      (input (hs := hs) (hb := hb) (P := P) hg n i)) := by
  refine R.admits balls full ((u.dual hs).tensor (xi hs u n)) _ ?_ ?_
  · refine (Cross.coord K P.V (xi₀ n).V).injective.comp (f := TensorProduct.map j _) ?_
    exact tensor_inj hj ((Site.cell_inj _ _).comp (P₁ i.val).injective)
  · have hP : Site.Stable (pw i.val).R (P₁ i.val).toLinearMap :=
      fun _ _ => (P₁ i.val).surjective _
    exact h.tensor (hP.post _ (R.inc (fun j : Fin n => power hs u j.val) i).maps) hv

end Ribbon
end LeanK6.Power.Half.Double.Fus.Forgotten

end

/-!
The two crossings preserve the nested subspaces of the uncut word and are compatible
with the Ξ projections.
-/
noncomputable section
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Fus.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
open LeanK6.Flag.TensorSlots.Regular.Channels LeanK6.TraceBounds.Center
attribute [local instance] tpFinite
namespace Ribbon
open LeanK6.Flag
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

include R balls full hq in
theorem alive (u : Form b hb Λ P) (J : Letter.{0} (matrixTable d) (read b)) (n i : ℕ) (hi : i < n) :
    (Site.rightSlot K J.V (P.V × (xi₀ n).V)).Preserves
      ((body (hs := hs) (hb := hb) (P := P) hg J n i).comp (arm (J.V → K) hg i)) := by
  rw [arm_eq hg J n i hi]
  exact Site.rear_preserves _ _ _ _ _ _ _
    (R.usable C hq hg balls full u n ⟨i,hi⟩ LinearMap.id Function.injective_id (Site.Stable.id (Q).R))

include R balls full hq in
theorem nested (u : Form b hb Λ P) (J : Letter.{0} (matrixTable d) (read b)) (n i : ℕ) (hi : i < n) :
    (Site.rightSlot K J.V (P.V × (xi₀ n).V)).Preserves
      (((body (hs := hs) (hb := hb) (P := P) hg J n i).comp (arm (J.V → K) hg i)).comp
      (Coev.right (Coev.dualModel K P.V) (Coev.dualModel K B) q.mulVecLin (Gate.U hg (J.V → K) i))) := by
  have e : ((Coev.dualModel K P.V).toLinearMap.comp q.mulVecLin.dualMap).comp
      (Coev.dualModel K B).symm.toLinearMap = qᵀ.mulVecLin := by
    apply LinearMap.ext
    intro v
    exact (Coev.dual_row q ((Coev.dualModel K B).symm v)).trans
      (congrArg (fun z => qᵀ *ᵥ z) ((Coev.dualModel K B).apply_symm_apply v))
  have h : Site.Stable (Q).R qᵀ.mulVecLin :=
    (Site.Stable.id (dual b hb C)).post qᵀ (State.transpose b hb C P.R hq)
  rw [arm_eq hg J n i hi,Coev.right,e,Site.rear_pre,LinearMap.id_comp]
  exact Site.rear_preserves _ _ _ _ _ _ _
    (R.usable C hq hg balls full u n ⟨i,hi⟩ qᵀ.mulVecLin (dual_inj (P := P) q g hg) h)

include R balls full in
theorem summand (u : Form b hb Λ P) (J : Letter.{0} (matrixTable d) (read b)) (n i : ℕ) (hi : i < n) :
    (Site.rightSlot K J.V (P.V × (xi₀ n).V)).Preserves
      (body (hs := hs) (hb := hb) (P := P) hg J n i) := by
  rw [body,dite_eq_left hi]
  exact Site.rear_preserves _ _ _ _ _ _ _
    (R.full_usable hg balls full u n ⟨i,hi⟩ LinearMap.id Function.injective_id (Site.Stable.id (Q).R))

include R balls full hq in
theorem full_vertical (u : Form b hb Λ P) (J : Letter.{0} (matrixTable d) (read b)) (n i : ℕ) (hi : i < n) :
    (Site.rightSlot K J.V (P.V × (xi₀ n).V)).Preserves
      ((body (hs := hs) (hb := hb) (P := P) hg J n i).comp
      (Coev.right (Coev.dualModel K P.V) (Coev.dualModel K B) q.mulVecLin (Gate.Y hg (J.V → K) i))) := by
  have e : ((Coev.dualModel K P.V).toLinearMap.comp q.mulVecLin.dualMap).comp
      (Coev.dualModel K B).symm.toLinearMap = qᵀ.mulVecLin := by
    apply LinearMap.ext
    intro v
    exact (Coev.dual_row q ((Coev.dualModel K B).symm v)).trans
      (congrArg (fun z => qᵀ *ᵥ z) ((Coev.dualModel K B).apply_symm_apply v))
  have h : Site.Stable (Q).R qᵀ.mulVecLin :=
    (Site.Stable.id (dual b hb C)).post qᵀ (State.transpose b hb C P.R hq)
  rw [body,dite_eq_left hi,Coev.right,e,Site.rear_pre,LinearMap.id_comp]
  exact Site.rear_preserves _ _ _ _ _ _ _
    (R.full_usable hg balls full u n ⟨i,hi⟩ qᵀ.mulVecLin (dual_inj (P := P) q g hg) h)

def capRate (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
    (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (P : Letter.{0} (matrixTable d) (read b)) (n : ℕ) :=
  (Fintype.card P.V : ℝ)^2 * Fintype.card (Layout.xi b hb hs P n).V

def glass (J : Letter.{0} (matrixTable d) (read b)) (n : ℕ) (i : Fin n) :=
  Site.detector (fun j : Fin n => pw j.val) J.A (s := antipode (read b)) (Q).R hv i

include R hq balls full in
def door (u : Form b hb Λ P) (D J : Letter.{0} (matrixTable d) (read b)) (n : ℕ) :
    Gate hg n (capRate b hb hs P n) ((P.V × D.V) → K) ((J.V × P.V × (xi₀ n).V) → K)
      (D.V → K) (J.V → K) where
  A := Site.leftSlot K P.V D.V
  B' := Site.rightSlot K J.V (P.V × (xi₀ n).V)
  front := Site.front D.A hr P.R
  descend := Site.front_descends _ _ _ q C hq
  body := body (hs := hs) (hb := hb) (P := P) hg J n
  inj := body_inj hg J n
  summand := R.summand hg balls full u J n
  vertical := R.full_vertical C hq hg balls full u J n
  dimension := by
    have hdim (i : ℕ) : finrank K ((site hg).power i).V = Fintype.card (pw i).V := by
      rw [(P₁ i).finrank_eq,finrank_pi]
    have hxi : Fintype.card (xi₀ n).V = ∑ i : Fin n, Fintype.card (pw i.val).V :=
      Fintype.card_sigma
    simp only [finrank_tensorProduct,finrank_pi,hdim,Fintype.card_prod,hxi,
      ← Finset.mul_sum,← Finset.sum_mul]
    ring
  active := R.alive C hq hg balls full u J n
  deeper := R.nested C hq hg balls full u J n
  detect i := (glass (hb := hb) (hs := hs) (P := P) J n i).mulVecLin
  fix i z := by
    rw [body,dite_eq_left i.isLt]
    exact (Site.det_rear (fun j : Fin n => pw j.val) J.A hr (Q).R hv i (P₁ i.val).toLinearMap i z).trans (ite_eq_left rfl)
  miss i k h z := by
    rw [body,dite_eq_left k.isLt]
    exact (Site.det_rear (fun j : Fin n => pw j.val) J.A hr (Q).R hv k (P₁ k.val).toLinearMap i z).trans (ite_eq_right h)
  size := by
    simp only [capRate,finrank_pi,Fintype.card_prod,Nat.cast_mul]
    exact le_of_eq (by ring)

include R in
theorem glass_cost (u : Form b hb Λ P) (z : Form b hb Λ J) (n : ℕ) (i : Fin n) :
    M.Support (z.tensor ((u.dual hs).tensor (xi hs u n)))
      (z.tensor ((u.dual hs).tensor (xi hs u n))) (glass (hb := hb) (hs := hs) (P := P) J n i) := by
  let θ := (u.dual hs).tensor (xi hs u n)
  have shield := (R.ident (u.dual hs)).place ((R.inc (fun j : Fin n => power hs u j.val) i).stitch
    (R.proj (fun j : Fin n => power hs u j.val) i))
  exact ((R.unbraid z θ).stitch (shield.place (R.ident z))).stitch (R.braid z θ)
end Ribbon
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

structure Hop (M : Forgotten b hb Λ) (u : Form b hb Λ U) (v : Form b hb Λ V) where
  m : Matrix V.V U.V K
  n : Matrix U.V V.V K
  fwd : M.Support u v m
  back : M.Support v u n
  id : ∀ x, n *ᵥ (m *ᵥ x) = x

namespace Hop
def apply (f : Hop M u v) := f.m.mulVecLin

omit [∀ j, NeZero (d j)] in
theorem iso (f : Hop M u v) (x : U.V → K) :
    M.alpha v (f.apply x) = M.alpha u x :=
  le_antisymm ((f.back.act _).trans_eq (congrArg (M.alpha u) (f.id x))) (f.fwd.act x)

def stitch (f : Hop M u v) (g : Hop M v w) : Hop M u w :=
  ⟨g.m * f.m,f.n * g.n,g.fwd.stitch f.fwd,f.back.stitch g.back,
    fun x => (Matrix.mulVec_mulVec ((g.m * f.m) *ᵥ x) f.n g.n).symm.trans
      ((congrArg (fun y => f.n *ᵥ (g.n *ᵥ y)) (Matrix.mulVec_mulVec x g.m f.m).symm).trans
        ((congrArg (fun y => f.n *ᵥ y) (g.id (f.m *ᵥ x))).trans (f.id x)))⟩

theorem stitch_at (f : Hop M u v) (g : Hop M v w) (x : U.V → K) :
    (f.stitch g).apply x = g.apply (f.apply x) :=
  (Matrix.mulVec_mulVec _ _ _).symm

def tensor (f : Hop M u v) (g : Hop M w z) : Hop M (u.tensor w) (v.tensor z) :=
  ⟨f.m ⊗ₖ g.m,f.n ⊗ₖ g.n,f.fwd.place g.fwd,f.back.place g.back,by
    intro x
    obtain ⟨x,rfl⟩ := (cc U.V W.V).surjective x
    induction x using TensorProduct.inductionOn with
    | add _ _ a b => simp only [map_add,Matrix.mulVec_add,a,b]
    | tmul x y => rw [Regular.kronecker_vector,Regular.kronecker_vector,f.id,g.id]⟩

theorem tensor_at (f : Hop M u v) (g : Hop M w z) (a : U.V → K) (b : W.V → K) :
    (f.tensor g).apply (cc _ _ (a ⊗ₜ[K] b)) = cc _ _ (f.apply a ⊗ₜ[K] g.apply b) :=
  Regular.kronecker_vector f.m g.m a b

def same (R : M.Ribbon hs) (u : Form b hb Λ U) : Hop M u u :=
  ⟨1,1,R.ident u,R.ident u,fun x =>
    (Matrix.one_mulVec ((1 : Matrix U.V U.V K) *ᵥ x)).trans (Matrix.one_mulVec x)⟩

omit [∀ j, NeZero (d j)] in
theorem same_at (x : U.V → K) : (same R u).apply x = x := Matrix.one_mulVec _

def turn {e : U.V ≃ V.V} (f : M.Support u v (perm K e)) (g : M.Support v u (perm K e.symm)) :
    Hop M u v :=
  ⟨_,_,f,g,fun x => by rw [relabel_vec,relabel_vec];exact (relabel K e).symm_apply_apply x⟩

def assoc (R : M.Ribbon hs) (u : Form b hb Λ U) (v : Form b hb Λ V) (w : Form b hb Λ W) :
    Hop M ((u.tensor v).tensor w) (u.tensor (v.tensor w)) :=
  turn (R.assoc u v w).1 (R.assoc u v w).2

def unassoc (R : M.Ribbon hs) (u : Form b hb Λ U) (v : Form b hb Λ V) (w : Form b hb Λ W) :
    Hop M (u.tensor (v.tensor w)) ((u.tensor v).tensor w) :=
  turn (R.assoc u v w).2 (R.assoc u v w).1

omit [∀ j, NeZero (d j)] in
theorem assoc_at (a : U.V → K) (c : V.V → K) (e : W.V → K) :
    (assoc R u v w).apply (cc _ _ (cc _ _ (a ⊗ₜ[K] c) ⊗ₜ[K] e)) =
      cc _ _ (a ⊗ₜ[K] cc _ _ (c ⊗ₜ[K] e)) :=
  (relabel_vec (Equiv.prodAssoc U.V V.V W.V) _).trans (shuffle_left a c e)

omit [∀ j, NeZero (d j)] in
theorem unassoc_at (a : U.V → K) (c : V.V → K) (e : W.V → K) :
    (unassoc R u v w).apply (cc _ _ (a ⊗ₜ[K] cc _ _ (c ⊗ₜ[K] e))) =
      cc _ _ (cc _ _ (a ⊗ₜ[K] c) ⊗ₜ[K] e) :=
  (relabel_vec (Equiv.prodAssoc U.V V.V W.V).symm _).trans (shuffle_right a c e)
end Hop
end LeanK6.Power.Half.Double.Fus.Forgotten

end
