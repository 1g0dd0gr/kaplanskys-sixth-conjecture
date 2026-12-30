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

public import LeanK6.TensorNorms.Filtrations.Natural
public import LeanK6.TensorNorms.Filtrations.Dual
public import LeanK6.TensorNorms.Filtrations.PairingGap
public import LeanK6.TensorNorms.ValuedFields.LocalExtension

@[expose] public section

/-! # §6.1 Labels for words with compatible actions and coactions, and exact norms after forgetting -/
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5100

namespace LeanK6.Power.Half.Double
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.Flag.TensorSlots
open scoped Kronecker

section Labels
variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H]
    [Fintype ι] [DecidableEq ι] {t : Table ι}

/-- Labels of an external product record both words even if the underlying letters
coincide. -/
inductive Spelling (K : Type) [Field K] : Type 1
  | atom {ι : Type} [Fintype ι] {t : Table ι} {x : Slot ι → K}
      (U : Letter.{0} t x)
  | unit
  | tensor (u v : Spelling K)
  | dual (u : Spelling K)
  | sum {n : ℕ} (u : Fin n → Spelling K)
  | box (w u v : Spelling K)

inductive Form (b : Basis ι K H) (hb : Fits b t) : Letter.{0} t (read b) → Type 1
  | atom (U) : Form b hb U
  | box (U) (u v : Spelling K) : Form b hb U
  | unit : Form b hb (Letter.empty b hb (read_valid b hb))
  | tensor {U V} (u : Form b hb U) (v : Form b hb V) :
      Form b hb (Letter.tensor b hb (read_valid b hb) U V)
  | dual {U} (hs : Function.Involutive (HopfAlgebra.antipode K (A := H))) (u : Form b hb U) :
      Form b hb (State.contra b hb hs U)
  | sum {n : ℕ} {U : Fin n → Letter.{0} t (read b)} (u : ∀ i, Form b hb (U i)) :
      Form b hb (State.sumWord U)

variable {b : Basis ι K H} {hb : Fits b t}

def Form.spelling {U : Letter.{0} t (read b)} : Form b hb U → Spelling K
  | .atom X => .atom X
  | .unit => .unit
  | .tensor u v => .tensor u.spelling v.spelling
  | .dual _ u => .dual u.spelling
  | .sum u => .sum fun i => (u i).spelling
  | .box X u v => .box (.atom X) u v

theorem Form.spelling_injective {U V : Letter.{0} t (read b)} (u : Form b hb U)
    (v : Form b hb V) (h : u.spelling = v.spelling) : U = V ∧ HEq u v := by
  induction u generalizing V with
  | atom X =>
    cases v <;> simp only [spelling] at h <;> cases h
    exact ⟨rfl,HEq.rfl⟩
  | unit =>
    cases v <;> simp only [spelling] at h <;> cases h
    exact ⟨rfl,HEq.rfl⟩
  | box X a c =>
    cases v <;> simp only [spelling] at h <;> cases h
    exact ⟨rfl,HEq.rfl⟩
  | tensor l r hl hr =>
    cases v <;> simp only [spelling] at h <;> try contradiction
    case tensor l' r' =>
      obtain ⟨e,f⟩ := Spelling.tensor.inj h
      obtain ⟨rfl,g⟩ := hl l' e
      obtain ⟨rfl,k⟩ := hr r' f
      rw [eq_of_heq g,eq_of_heq k]
      exact ⟨rfl,HEq.rfl⟩
  | dual hs l hl =>
    cases v <;> simp only [spelling] at h <;> try contradiction
    case dual hs' l' =>
      obtain ⟨rfl,g⟩ := hl l' (Spelling.dual.inj h)
      rw [eq_of_heq g]
      exact ⟨rfl,HEq.rfl⟩
  | @sum n X f hf =>
    cases v <;> simp only [spelling] at h <;> try contradiction
    case sum n' X' f' =>
      obtain ⟨rfl,g⟩ := Spelling.sum.inj h
      have hs := fun i => hf i (f' i) (congrFun (eq_of_heq g) i)
      have hX : X = X' := funext fun i => (hs i).1
      subst X'
      rw [show f = f' from funext fun i => eq_of_heq (hs i).2]
      exact ⟨rfl,HEq.rfl⟩

def perm (K : Type) [Field K] {X Y : Type} [DecidableEq Y] (e : X ≃ Y) : Matrix Y X K :=
  Matrix.of fun y x => if y = e x then 1 else 0

def insertCell {n : ℕ} {x : Slot ι → K} (U : Fin n → Letter.{0} t x) (i : Fin n) :
    Matrix (State.sumWord U).V (U i).V K :=
  Matrix.of fun (a : Σ r, (U r).V) j => if a = ⟨i,j⟩ then 1 else 0

def removeCell {n : ℕ} {x : Slot ι → K} (U : Fin n → Letter.{0} t x) (i : Fin n) :
    Matrix (U i).V (State.sumWord U).V K :=
  (insertCell U i)ᵀ

end Labels

variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι}



structure Forgotten (b : Basis ι (Local p) H) (hb : Fits b t) where
  gauge : ∀ {U V}, Form b hb U → Form b hb V → arrows U.R V.R → WithTop ℝ
  norm : ∀ {U V} (u : Form b hb U) (v : Form b hb V), IsNorm (ν p) (gauge u v)
  C : ℝ
  nonneg : 0 ≤ C
  gap : ∀ {U V} (u : Form b hb U) (v : Form b hb V)
    (e : arrows V.R U.R ≃ₗ[(Local p)] Dual (Local p) (arrows U.R V.R)),
    (∀ f g, e f g = Matrix.trace (f.val * g.val)) →
    PairingGap (ν p) (gauge u v) (gauge v u) e C
  comp : ∀ {U V W} (u : Form b hb U) (v : Form b hb V) (w : Form b hb W)
    (g : arrows V.R W.R) (f : arrows U.R V.R),
    gauge v w g + gauge u v f ≤ gauge u w ⟨g.val * f.val,arrows.comp g.property f.property⟩
  tensor : ∀ {U V W Z} (u : Form b hb U) (v : Form b hb V)
    (w : Form b hb W) (z : Form b hb Z) (f : arrows U.R V.R) (g : arrows W.R Z.R),
    gauge (u.tensor w) (v.tensor z)
      ⟨f.val ⊗ₖ g.val,arrows.tensor (read_valid b hb) f.property g.property⟩ =
    gauge u v f + gauge w z g
  unit : gauge .unit .unit ⟨1,arrows.ident _⟩ = 0

namespace Forgotten

variable {b : Basis ι (Local p) H} {hb : Fits b t} (M : Forgotten b hb)
    {U V W Z : Letter.{0} t (read b)}

def Support (u : Form b hb U) (v : Form b hb V) (f : Matrix V.V U.V (Local p)) : Prop :=
  ∃ h : f ∈ arrows U.R V.R, 0 ≤ M.gauge u v ⟨f,h⟩

theorem Support.val {u : Form b hb U} {v : Form b hb V} {f : Matrix V.V U.V (Local p)}
    {M : Forgotten b hb} (h : M.Support u v f) (hf : f ∈ arrows U.R V.R) :
    0 ≤ M.gauge u v ⟨f,hf⟩ := by
  obtain ⟨_,h⟩ := h
  exact h

theorem Support.maps {u : Form b hb U} {v : Form b hb V} {f : Matrix V.V U.V (Local p)}
    {M : Forgotten b hb} (h : M.Support u v f) : f ∈ arrows U.R V.R := h.choose

structure Ribbon (M : Forgotten b hb)
    (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))) : Prop where
  ident : ∀ {U} (u : Form b hb U), M.Support u u 1
  inc : ∀ {n} {U : Fin n → Letter.{0} t (read b)} (u : ∀ i, Form b hb (U i)) (i),
    M.Support (u i) (.sum u) (insertCell U i)
  proj : ∀ {n} {U : Fin n → Letter.{0} t (read b)} (u : ∀ i, Form b hb (U i)) (i),
    M.Support (.sum u) (u i) (removeCell U i)
  assoc : ∀ {U V W} (u : Form b hb U) (v : Form b hb V) (w : Form b hb W),
    M.Support ((u.tensor v).tensor w) (u.tensor (v.tensor w))
        (perm (Local p) (Equiv.prodAssoc U.V V.V W.V)) ∧
    M.Support (u.tensor (v.tensor w)) ((u.tensor v).tensor w)
        (perm (Local p) (Equiv.prodAssoc U.V V.V W.V).symm)
  lunit : ∀ {U} (u : Form b hb U),
    M.Support (.tensor .unit u) u (perm (Local p) (Equiv.punitProd U.V)) ∧
    M.Support u (.tensor .unit u) (perm (Local p) (Equiv.punitProd U.V).symm)
  runit : ∀ {U} (u : Form b hb U),
    M.Support (u.tensor .unit) u (perm (Local p) (Equiv.prodPUnit U.V)) ∧
    M.Support u (u.tensor .unit) (perm (Local p) (Equiv.prodPUnit U.V).symm)
  dunit : M.Support (.dual hs .unit) .unit (1 : Matrix Unit Unit (Local p)) ∧ M.Support .unit (.dual hs .unit) (1 : Matrix Unit Unit (Local p))
  reverse : ∀ {U V} (u : Form b hb U) (v : Form b hb V),
    M.Support ((u.tensor v).dual hs) ((v.dual hs).tensor (u.dual hs))
        (perm (Local p) (Equiv.prodComm U.V V.V)) ∧
    M.Support ((v.dual hs).tensor (u.dual hs)) ((u.tensor v).dual hs)
        (perm (Local p) (Equiv.prodComm U.V V.V).symm)
  pivot : ∀ {U} (u : Form b hb U),
    M.Support u ((u.dual hs).dual hs) (1 : Matrix U.V U.V (Local p)) ∧ M.Support ((u.dual hs).dual hs) u (1 : Matrix U.V U.V (Local p))
  braid : ∀ {U V} (u : Form b hb U) (v : Form b hb V),
    M.Support (u.tensor v) (v.tensor u) (cross U.A V.R)
  unbraid : ∀ {U V} (u : Form b hb U) (v : Form b hb V),
    M.Support (v.tensor u) (u.tensor v) (inverseCross U.A V.R (antipode (read b)))
  cup : ∀ {U} (u : Form b hb U),
    M.Support .unit ((u.dual hs).tensor u) (Duality.cup (Local p) U.V)
  cupLeft : ∀ {U} (u : Form b hb U),
    M.Support .unit (u.tensor (u.dual hs)) (Duality.cup (Local p) U.V)
  capLeft : ∀ {U} (u : Form b hb U),
    M.Support ((u.dual hs).tensor u) .unit (Duality.cap (Local p) U.V)
  cap : ∀ {U} (u : Form b hb U),
    M.Support (u.tensor (u.dual hs)) .unit (Duality.cap (Local p) U.V)

end Forgotten
end LeanK6.Power.Half.Double
