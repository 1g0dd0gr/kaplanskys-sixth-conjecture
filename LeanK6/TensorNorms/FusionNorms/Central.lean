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

public import LeanK6.TensorNorms.WordNorms.Central
public import LeanK6.TensorNorms.Filtrations.Form
public import LeanK6.TensorNorms.FusionNorms.Form

@[expose] public section

/-!
# Spaces of central morphisms and their norm estimates in K
-/


noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5100

namespace LeanK6.Power.Half.Double.Fus
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.Flag.TensorSlots
open scoped Kronecker


/-- The morphisms of K between words, seen in Rep D(H) through the faithful functor
K → Z(C) = Rep D(H). They are subspaces of the morphism spaces of Rep D(H). The objects Λ are
the images of the simple objects of K, so there are only scalars between them, and each word
is a direct sum of simple objects of K. -/
structure Homs {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} (b : Basis ι K H) (hb : Fits b t) {Sm : Type}
    (Λ : Labels Sm (Letter.{0} t (read b))) where
  hom : ∀ {U V}, Form b hb Λ U → Form b hb Λ V → Submodule K (Matrix V.V U.V K)
  le : ∀ {U V} (u : Form b hb Λ U) (v : Form b hb Λ V), hom u v ≤ Maps U V
  comp : ∀ {U V W} {u : Form b hb Λ U} {v : Form b hb Λ V} {w : Form b hb Λ W}
    {g : Matrix W.V V.V K} {f : Matrix V.V U.V K},
    g ∈ hom v w → f ∈ hom u v → g * f ∈ hom u w
  tensor : ∀ {U V W Z} {u : Form b hb Λ U} {v : Form b hb Λ V} {w : Form b hb Λ W}
    {z : Form b hb Λ Z} {f : Matrix V.V U.V K} {g : Matrix Z.V W.V K},
    f ∈ hom u v → g ∈ hom w z → f ⊗ₖ g ∈ hom (u.tensor w) (v.tensor z)
  nonempty : ∀ i, Nonempty (Λ i).V
  scalar : ∀ i, ∀ f ∈ hom (.atom i) (.atom i), ∃ c : K, f = c • (1 : Matrix (Λ i).V (Λ i).V K)
  distinct : ∀ i j, i ≠ j → ∀ f ∈ hom (.atom i) (.atom j), f = 0
  split : ∀ {U} (u : Form b hb Λ U), ∃ (m : Sm → ℕ)
    (e : ∀ i, Fin (m i) → hom (.atom i) u) (q : ∀ i, Fin (m i) → hom u (.atom i)),
    ∀ [Fintype Sm], ∑ i, ∑ a, (e i a).val * (q i a).val = 1

theorem Homs.arr {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} {hb : Fits b t} {Sm : Type} {Λ : Labels Sm (Letter.{0} t (read b))}
    (𝓚 : Homs b hb Λ) {U V : Letter.{0} t (read b)} {u : Form b hb Λ U} {v : Form b hb Λ V}
    {f : Matrix V.V U.V K} (h : f ∈ 𝓚.hom u v) : f ∈ arrows U.R V.R := (𝓚.le u v h).1


variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι}



structure Central {b : Basis ι (Local p) H} {hb : Fits b t} {Sm : Type} {Λ : Labels Sm (Letter.{0} t (read b))}
    (𝓚 : Homs b hb Λ) (N : ℕ) where
  hN : N ≠ 0
  r : ∀ {U V} (u : Form b hb Λ U) (v : Form b hb Λ V), 𝓚.hom u v → WithTop ℝ
  norm : ∀ {U V} (u : Form b hb Λ U) (v : Form b hb Λ V), IsNorm (ν p) (r u v)
  gap : ∀ {U V} (u : Form b hb Λ U) (v : Form b hb Λ V)
    (e : 𝓚.hom v u ≃ₗ[(Local p)] Dual (Local p) (𝓚.hom u v)),
    (∀ f g, e f g = Matrix.trace (f.val * g.val)) →
    PairingGap (ν p) (r u v) (r v u) e (ν p ((N : Local p)^2))
  comp : ∀ {U V W} (u : Form b hb Λ U) (v : Form b hb Λ V) (w : Form b hb Λ W)
    (g : 𝓚.hom v w) (f : 𝓚.hom u v),
    r v w g + r u v f ≤ r u w ⟨g.val * f.val,𝓚.comp g.property f.property⟩
  tensor : ∀ {U V W Z} (u : Form b hb Λ U) (v : Form b hb Λ V)
    (w : Form b hb Λ W) (z : Form b hb Λ Z) (f : 𝓚.hom u v) (g : 𝓚.hom w z),
    r u v f + r w z g ≤ r (u.tensor w) (v.tensor z)
      (⟨f.val ⊗ₖ g.val,𝓚.tensor f.property g.property⟩ :
        𝓚.hom (u.tensor w) (v.tensor z))

namespace Central

variable {N : ℕ} {b : Basis ι (Local p) H} {hb : Fits b t} {Sm : Type}
    {Λ : Labels Sm (Letter.{0} t (read b))} [Fintype Sm] [DecidableEq Sm] {𝓚 : Homs b hb Λ} (M : Central 𝓚 N)
    {U V W Z : Letter.{0} t (read b)}

def Support (u : Form b hb Λ U) (v : Form b hb Λ V) (f : Matrix V.V U.V (Local p)) : Prop :=
  ∃ h : f ∈ 𝓚.hom u v, 0 ≤ M.r u v ⟨f,h⟩

theorem Support.val {u : Form b hb Λ U} {v : Form b hb Λ V} {f : Matrix V.V U.V (Local p)}
    {M : Central 𝓚 N} (h : M.Support u v f) (hf : f ∈ 𝓚.hom u v) :
    0 ≤ M.r u v ⟨f,hf⟩ := by
  obtain ⟨_,h⟩ := h
  exact h

theorem Support.maps {u : Form b hb Λ U} {v : Form b hb Λ V} {f : Matrix V.V U.V (Local p)}
    {M : Central 𝓚 N} (h : M.Support u v f) : f ∈ 𝓚.hom u v := h.choose

structure Ribbon (M : Central 𝓚 N)
    (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))) : Prop where
  ident : ∀ {U} (u : Form b hb Λ U), M.Support u u 1
  inc : ∀ {n} {U : Fin n → Letter.{0} t (read b)} (u : ∀ i, Form b hb Λ (U i)) (i),
    M.Support (u i) (.sum u) (insertCell U i)
  proj : ∀ {n} {U : Fin n → Letter.{0} t (read b)} (u : ∀ i, Form b hb Λ (U i)) (i),
    M.Support (.sum u) (u i) (removeCell U i)
  assoc : ∀ {U V W} (u : Form b hb Λ U) (v : Form b hb Λ V) (w : Form b hb Λ W),
    M.Support ((u.tensor v).tensor w) (u.tensor (v.tensor w))
        (perm (Local p) (Equiv.prodAssoc U.V V.V W.V)) ∧
    M.Support (u.tensor (v.tensor w)) ((u.tensor v).tensor w)
        (perm (Local p) (Equiv.prodAssoc U.V V.V W.V).symm)
  lunit : ∀ {U} (u : Form b hb Λ U),
    M.Support (.tensor .unit u) u (perm (Local p) (Equiv.punitProd U.V)) ∧
    M.Support u (.tensor .unit u) (perm (Local p) (Equiv.punitProd U.V).symm)
  runit : ∀ {U} (u : Form b hb Λ U),
    M.Support (u.tensor .unit) u (perm (Local p) (Equiv.prodPUnit U.V)) ∧
    M.Support u (u.tensor .unit) (perm (Local p) (Equiv.prodPUnit U.V).symm)
  dunit : M.Support (.dual hs .unit) .unit (1 : Matrix Unit Unit (Local p)) ∧ M.Support .unit (.dual hs .unit) (1 : Matrix Unit Unit (Local p))
  reverse : ∀ {U V} (u : Form b hb Λ U) (v : Form b hb Λ V),
    M.Support ((u.tensor v).dual hs) ((v.dual hs).tensor (u.dual hs))
        (perm (Local p) (Equiv.prodComm U.V V.V)) ∧
    M.Support ((v.dual hs).tensor (u.dual hs)) ((u.tensor v).dual hs)
        (perm (Local p) (Equiv.prodComm U.V V.V).symm)
  pivot : ∀ {U} (u : Form b hb Λ U),
    M.Support u ((u.dual hs).dual hs) (1 : Matrix U.V U.V (Local p)) ∧ M.Support ((u.dual hs).dual hs) u (1 : Matrix U.V U.V (Local p))
  braid : ∀ {U V} (u : Form b hb Λ U) (v : Form b hb Λ V),
    M.Support (u.tensor v) (v.tensor u) (cross U.A V.R)
  unbraid : ∀ {U V} (u : Form b hb Λ U) (v : Form b hb Λ V),
    M.Support (v.tensor u) (u.tensor v) (inverseCross U.A V.R (antipode (read b)))
  cup : ∀ {U} (u : Form b hb Λ U),
    M.Support .unit ((u.dual hs).tensor u) (Duality.cup (Local p) U.V)
  cupLeft : ∀ {U} (u : Form b hb Λ U),
    M.Support .unit (u.tensor (u.dual hs)) (Duality.cup (Local p) U.V)
  capLeft : ∀ {U} (u : Form b hb Λ U),
    M.Support ((u.dual hs).tensor u) .unit (Duality.cap (Local p) U.V)
  cap : ∀ {U} (u : Form b hb Λ U),
    M.Support (u.tensor (u.dual hs)) .unit (Duality.cap (Local p) U.V)


def Controls (Q : Central 𝓚 N) (M : Forgotten b hb Λ) : Prop :=
  ∀ {U V} (u : Form b hb Λ U) (v : Form b hb Λ V) (f : 𝓚.hom u v),
    Q.r u v f ≤ M.gauge u v ⟨f.val,𝓚.arr f.property⟩

namespace Controls
variable {Q : Central 𝓚 N} {M : Forgotten b hb Λ} (h : Q.Controls M)
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}

include h in
theorem support {u : Form b hb Λ U} {v : Form b hb Λ V} {f : Matrix V.V U.V (Local p)}
    (hf : Q.Support u v f) : M.Support u v f := by
  obtain ⟨a,z⟩ := hf
  exact ⟨𝓚.arr a,z.trans (h u v ⟨_,a⟩)⟩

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
end LeanK6.Power.Half.Double.Fus
