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

public import LeanK6.Divisibility.ProductActions.RDPad

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ultra LeanK6.Orthogonal
open scoped TensorProduct Kronecker
set_option maxHeartbeats 420000
set_option maxRecDepth 5500
variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra (Local p) H] {b : Basis ι (Local p) H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {HE : Type} [Ring HE] [HopfAlgebra (Local p) HE]
  (be : Basis (ι × ι) (Local p) HE) (hbe : Fits be (times t t))
  {he : read be = grid (read b) (cop (read b))}



variable {N : ℕ} {Q : Central b hb N} (R : Q.Ribbon hs)
  (hse : Function.Involutive (HopfAlgebra.antipode (Local p) (A:=HE)))
  {U V W Z : Letter.{0} (times t t) (read be)}
  {S : Cover hb hs he U} {T : Cover hb hs he V}
  {L : Cover hb hs he W} {P : Cover hb hs he Z}
  {r s : WithTop ℝ}

local notation "K" => Local p

namespace Tile

variable {X Y : Letter.{0} t (read b)}
    (u : Form b hb X) (v : Form b hb Y)

variable (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A:=H)))
    (he : read be = grid (read b) (cop (read b)))

theorem merge_val (R : Q.Ribbon hs) :
    ((flat be hs he u).tensor be hbe (flat be hs he v)).Allows Q
      (flat be hs he (v.tensor u)) 0 (perm K (pack X.V Y.V)) := by
  refine Cover.via_perm be ((flat be hs he u).tensor be hbe (flat be hs he v))
    (flat be hs he (v.tensor u)) (Q:=Q)
    (pack X.V Y.V) (fun _ => ()) (fun _ => (Equiv.prodComm Y.V X.V).symm)
    (fun _ => Equiv.refl (Y.V × X.V)) (fun _ => (R.reverse v u).2) ?_ ?_
  · intro i
    have h := R.ident (v.tensor u)
    change Q.Support (v.tensor u) (v.tensor u) (perm K (Equiv.refl (Y.V × X.V)))
    rw [show perm K (Equiv.refl (Y.V × X.V)) = 1 by ext; simp [perm,Matrix.one_apply]]
    exact h
  · rintro ⟨_,_⟩ ⟨⟨a,b'⟩,c,d⟩ ⟨⟨r,s⟩,w,z⟩
    rw [Cover.left_tensor]
    change (flat be hs he u).left () (b',d) (r,z) * (flat be hs he v).left () (a,c) (s,w) =
      (flat be hs he (v.tensor u)).left () ((a,b'),(c,d)) ((s,r),(w,z))
    rw [plain,plain,plain]
    change _ = if ((a,b'),(c,d)) = ((s,r),(w,z)) then 1 else 0
    simp only [Prod.mk.injEq,ite_and]
    split_ifs <;> simp_all

end Tile
end LeanK6.TraceBounds.External

/-! # Quantitative composition on all external covers. -/
noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ultra LeanK6.Orthogonal
open scoped TensorProduct Kronecker
set_option maxHeartbeats 420000
set_option maxRecDepth 5500
variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra (Local p) H] {b : Basis ι (Local p) H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {HE : Type} [Ring HE] [HopfAlgebra (Local p) HE]
  (be : Basis (ι × ι) (Local p) HE) (hbe : Fits be (times t t))
  {he : read be = grid (read b) (cop (read b))}



variable {N : ℕ} {Q : Central b hb N} (R : Q.Ribbon hs)
  (hse : Function.Involutive (HopfAlgebra.antipode (Local p) (A:=HE)))
  {U V W Z : Letter.{0} (times t t) (read be)}
  {S : Cover hb hs he U} {T : Cover hb hs he V}
  {L : Cover hb hs he W} {P : Cover hb hs he Z}
  {r s : WithTop ℝ}

local notation "K" => Local p


namespace Cover.Allows

theorem arrow {F : Matrix V.V U.V (Local p)} (h : S.Allows Q T r F) :
    F ∈ Maps U V :=
  ((S.allows_iff Q T r F).mp h).choose

theorem comp {F : Matrix V.V U.V (Local p)} {G : Matrix W.V V.V (Local p)}
    (g : T.Allows Q L s G) (f : S.Allows Q T r F) :
    S.Allows Q L (s+r) (G * F) := by
  obtain ⟨hf,af⟩ := (S.allows_iff Q T r F).mp f
  obtain ⟨hg,ag⟩ := (T.allows_iff Q L s G).mp g
  exact (S.allows_iff Q L _ _).mpr
    ⟨Maps.comp hg hf,(add_le_add ag af).trans (S.cost_comp Q T L ⟨F,hf⟩ ⟨G,hg⟩)⟩

theorem link {F : Matrix V.V U.V (Local p)} {G : Matrix W.V V.V (Local p)}
    (g : T.Allows Q L 0 G) (f : S.Allows Q T 0 F) :
    S.Allows Q L 0 (G * F) := by
  obtain ⟨hf,af⟩ := (S.allows_iff Q T 0 F).mp f
  obtain ⟨hg,ag⟩ := (T.allows_iff Q L 0 G).mp g
  refine (S.allows_iff Q L _ _).mpr ⟨Maps.comp hg hf,?_⟩
  exact (add_nonneg ag af).trans (S.cost_comp Q T L ⟨F,hf⟩ ⟨G,hg⟩)

theorem tensor {F : Matrix V.V U.V (Local p)} {G : Matrix Z.V W.V (Local p)}
    (f : S.Allows Q T r F) (g : L.Allows Q P s G) :
    (S.tensor be hbe L).Allows Q (T.tensor be hbe P) (r+s) (F ⊗ₖ G) := by
  obtain ⟨hf,af⟩ := (S.allows_iff Q T r F).mp f
  obtain ⟨hg,ag⟩ := (L.allows_iff Q P s G).mp g
  exact ((S.tensor be hbe L).allows_iff Q (T.tensor be hbe P) _ _).mpr
    ⟨Maps.tensor be hbe hf hg,
      (add_le_add af ag).trans (S.cost_tensor be hbe L T P Q ⟨F,hf⟩ ⟨G,hg⟩)⟩

theorem join {F : Matrix V.V U.V (Local p)} {G : Matrix Z.V W.V (Local p)}
    (f : S.Allows Q T 0 F) (g : L.Allows Q P 0 G) :
    (S.tensor be hbe L).Allows Q (T.tensor be hbe P) 0 (F ⊗ₖ G) := by
  have h := tensor be hbe f g
  rw [add_zero] at h
  exact h

theorem tiled (X Y : Tile b hb) (F : Matrix Y.V X.V (Local p))
    (h : Admits Q X Y r F) :
    (Cover.singleton hs he X).Allows Q (Cover.singleton hs he Y) r F := by
  rintro ⟨⟩ ⟨⟩
  change Admits Q X Y r ((1 : Matrix Y.V Y.V K) * F * (1 : Matrix X.V X.V K))
  rwa [Matrix.one_mul, Matrix.mul_one]

theorem finite (S : Cover hb hs he U) (T : Cover hb hs he V)
    {F : Matrix V.V U.V (Local p)} (hF : F ∈ Maps U V) :
    ∃ c : ℝ, S.Allows Q T c F := by
  let f : Maps U V := ⟨F,hF⟩
  obtain ⟨c,hc⟩ : ∃ c : ℝ, (c : WithTop ℝ) ≤ S.cost Q T f := by
    generalize S.cost Q T f = z
    induction z using WithTop.recTopCoe with
    | top => exact ⟨0,le_top⟩
    | coe a => exact ⟨a,le_rfl⟩
  exact ⟨c,(S.allows_iff Q T _ F).mpr ⟨hF,hc⟩⟩

end Cover.Allows
end LeanK6.TraceBounds.External
