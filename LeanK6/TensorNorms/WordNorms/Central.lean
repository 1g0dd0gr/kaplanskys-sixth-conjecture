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

public import LeanK6.TensorNorms.Filtrations.Form

@[expose] public section

/-!
# Central Hom norms and trace bounds
-/
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5100

namespace LeanK6.Power.Half.Double
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.Flag.TensorSlots
open scoped Kronecker


section MatrixMaps

variable {K H ι : Type} [Field K] [Fintype ι] {t : Table ι} {x : Slot ι → K}
    {U V W Z : Letter.{0} t x}

def coArrows {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (R : Coaction x A) (S : Coaction x B) : Submodule K (Matrix B A K) where
  carrier := {f | ∀ j, f * R.mat j = S.mat j * f}
  add_mem' := by
    intro f g hf hg j
    rw [Matrix.add_mul,Matrix.mul_add,hf,hg]
  zero_mem' := fun j => by rw [Matrix.zero_mul,Matrix.mul_zero]
  smul_mem' := by
    intro c f hf j
    rw [Matrix.smul_mul,Matrix.mul_smul,hf]

abbrev Maps (U V : Letter.{0} t x) : Submodule K (Matrix V.V U.V K) :=
  arrows U.R V.R ⊓ coArrows U.A V.A

namespace Maps

theorem ident (U : Letter.{0} t x) : (1 : Matrix U.V U.V K) ∈ Maps U U :=
  ⟨arrows.ident _,fun j => by rw [Matrix.one_mul,Matrix.mul_one]⟩

theorem comp {g : Matrix W.V V.V K} {f : Matrix V.V U.V K}
    (hg : g ∈ Maps V W) (hf : f ∈ Maps U V) : g * f ∈ Maps U W := by
  refine ⟨arrows.comp hg.1 hf.1, ?_⟩
  intro j
  rw [Matrix.mul_assoc,hf.2 j,← Matrix.mul_assoc,hg.2 j,Matrix.mul_assoc]

variable [Ring H] [HopfAlgebra K H] [DecidableEq ι] (b : Basis ι K H) (hb : Fits b t)
  {U V W Z : Letter.{0} t (read b)}

theorem tensor {f : Matrix V.V U.V K} {g : Matrix Z.V W.V K}
    (hf : f ∈ Maps U V) (hg : g ∈ Maps W Z) :
    f ⊗ₖ g ∈ Maps (Letter.tensor b hb (read_valid b hb) U W)
      (Letter.tensor b hb (read_valid b hb) V Z) := by
  refine ⟨arrows.tensor (read_valid b hb) hf.1 hg.1,?_⟩
  intro j
  change (f ⊗ₖ g) * (U.A.tensor (read_valid b hb) W.A).mat j =
    (V.A.tensor (read_valid b hb) Z.A).mat j * (f ⊗ₖ g)
  simp only [Coaction.tensor,combine_apply,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_kronecker_mul,hf.2 _,hg.2 _]

end Maps
end MatrixMaps

variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι}



structure Central (b : Basis ι (Local p) H) (hb : Fits b t) (N : ℕ) where
  hN : N ≠ 0
  r : ∀ {U V}, Form b hb U → Form b hb V → Maps U V → WithTop ℝ
  norm : ∀ {U V} (u : Form b hb U) (v : Form b hb V), IsNorm (ν p) (r u v)
  gap : ∀ {U V} (u : Form b hb U) (v : Form b hb V)
    (e : Maps V U ≃ₗ[(Local p)] Dual (Local p) (Maps U V)),
    (∀ f g, e f g = Matrix.trace (f.val * g.val)) →
    PairingGap (ν p) (r u v) (r v u) e (ν p ((N : Local p)^2))
  comp : ∀ {U V W} (u : Form b hb U) (v : Form b hb V) (w : Form b hb W)
    (g : Maps V W) (f : Maps U V),
    r v w g + r u v f ≤ r u w ⟨g.val * f.val,Maps.comp g.property f.property⟩
  tensor : ∀ {U V W Z} (u : Form b hb U) (v : Form b hb V)
    (w : Form b hb W) (z : Form b hb Z) (f : Maps U V) (g : Maps W Z),
    r u v f + r w z g ≤ r (u.tensor w) (v.tensor z)
      ⟨f.val ⊗ₖ g.val,Maps.tensor b hb f.property g.property⟩

namespace Central

variable {N : ℕ} {b : Basis ι (Local p) H} {hb : Fits b t} (M : Central b hb N)
    {U V W Z : Letter.{0} t (read b)}

def Support (u : Form b hb U) (v : Form b hb V) (f : Matrix V.V U.V (Local p)) : Prop :=
  ∃ h : f ∈ Maps U V, 0 ≤ M.r u v ⟨f,h⟩

theorem Support.val {u : Form b hb U} {v : Form b hb V} {f : Matrix V.V U.V (Local p)}
    {M : Central b hb N} (h : M.Support u v f) (hf : f ∈ Maps U V) :
    0 ≤ M.r u v ⟨f,hf⟩ := by
  obtain ⟨_,h⟩ := h
  exact h

theorem Support.maps {u : Form b hb U} {v : Form b hb V} {f : Matrix V.V U.V (Local p)}
    {M : Central b hb N} (h : M.Support u v f) : f ∈ Maps U V := h.choose

structure Ribbon (M : Central b hb N)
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


def Controls (Q : Central b hb N) (M : Forgotten b hb) : Prop :=
  ∀ {U V} (u : Form b hb U) (v : Form b hb V) (f : Maps U V),
    Q.r u v f ≤ M.gauge u v ⟨f.val,f.property.1⟩

namespace Controls
variable {Q : Central b hb N} {M : Forgotten b hb} (h : Q.Controls M)
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}

include h in
theorem support {u : Form b hb U} {v : Form b hb V} {f : Matrix V.V U.V (Local p)}
    (hf : Q.Support u v f) : M.Support u v f := by
  obtain ⟨a,z⟩ := hf
  exact ⟨a.1,z.trans (h u v ⟨_,a⟩)⟩

include h in
theorem ribbon (a : Q.Ribbon hs) : M.Ribbon hs where
  ident u := h.support (a.ident u)
  inc u i := h.support (a.inc u i)
  proj u i := h.support (a.proj u i)
  assoc u v w := ⟨h.support (a.assoc u v w).1,h.support (a.assoc u v w).2⟩
  lunit u := ⟨h.support (a.lunit u).1,h.support (a.lunit u).2⟩
  runit u := ⟨h.support (a.runit u).1,h.support (a.runit u).2⟩
  dunit := ⟨h.support a.dunit.1,h.support a.dunit.2⟩
  reverse u v := ⟨h.support (a.reverse u v).1,h.support (a.reverse u v).2⟩
  pivot u := ⟨h.support (a.pivot u).1,h.support (a.pivot u).2⟩
  braid u v := h.support (a.braid u v)
  unbraid u v := h.support (a.unbraid u v)
  cup u := h.support (a.cup u)
  cap u := h.support (a.cap u)
  cupLeft u := h.support (a.cupLeft u)
  capLeft u := h.support (a.capLeft u)

end Controls
end Central
end LeanK6.Power.Half.Double
