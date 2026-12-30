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

public import LeanK6.TensorNorms.CompatibleBases.Trivalent
public import LeanK6.TensorNorms.CompatibleBases.Weights

/-! # Cancellation of the scalar normalizations on internal edges -/
@[expose] public section
noncomputable section
namespace LeanK6.Simple.Data
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.Ribbon LeanK6.Exhaust LeanK6.Tower Module Matrix Filter
open LeanK6.IntegralTensors.Orbit LeanK6.Orthogonal
open scoped Kronecker
open LeanK6.Flag.TensorSlots

attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

variable {p : ℕ} [Fact p.Prime] {H ι S : Type} [Ring H] [HopfAlgebra (PadicAlgCl p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (PadicAlgCl p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H))}
    [Fintype S] [DecidableEq S] (T : Data b hb hs S) {N : ℕ} (G : ℕ → T.Stage)

local notation "k" => PadicAlgCl p


variable (z : S → ℕ → (PadicAlgCl p)ˣ)

/-- On a tree without direct sums each internal edge occurs once with each sign. Thus the
scalar factors cancel without a uniform bound. -/
def charge (z : S → ℕ → kˣ) (n : ℕ) : W S → kˣ
  | .atom a => z a n
  | .unit => 1
  | .tensor u v => charge z n u * charge z n v
  | .dual u => (charge z n u)⁻¹
  | .sum _ => 1

abbrev Balanced (u v : W S) (f : ℕ → T.Mat u v) :=
  T.Bound G u v (fun n => (↑(charge z n u / charge z n v) : k) • f n)

variable {T G z} {u v w y : W S} (D : T.Good N G)
namespace Balanced

theorem of_equal {f : ℕ → T.Mat u v} (hf : T.Bound G u v f)
    (he : ∀ n, charge z n u = charge z n v) : T.Balanced G z u v f := by
  apply hf.congr
  intro n
  rw [he,div_self',Units.val_one,one_smul]

theorem congr {f a : ℕ → T.Mat u v} (hf : T.Balanced G z u v f)
    (he : ∀ n, f n = a n) : T.Balanced G z u v a := (funext he : f = a) ▸ hf

include D in
theorem comp {a : ℕ → T.Mat v w} {f : ℕ → T.Mat u v}
    (ha : T.Balanced G z v w a) (hf : T.Balanced G z u v f) :
    T.Balanced G z u w fun n => a n * f n := by
  apply (Bound.comp D ha hf).congr
  intro n
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Units.val_mul,mul_comm (_ / _),
    div_mul_div_cancel]

include D in
theorem tensor {a : ℕ → T.Mat w y} {f : ℕ → T.Mat u v}
    (hf : T.Balanced G z u v f) (ha : T.Balanced G z w y a) :
    T.Balanced G z (u.tensor w) (v.tensor y) fun n => f n ⊗ₖ a n := by
  apply (Bound.tensor D hf ha).congr
  intro n
  rw [Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,← Units.val_mul,
    div_mul_div_comm,charge,charge]

include D in
theorem scalar {a : S} {f : ℕ → T.Mat (.atom a) (.atom a)} {s : ℕ → k}
    (hf : T.Balanced G z (.atom a) (.atom a) f) (he : ∀ n, f n = s n • 1) :
    Bdd s := by
  have hu : T.Bound G (.atom a) (.atom a) f := by
    unfold Balanced at hf
    exact hf.congr fun n => by rw [div_self',Units.val_one,one_smul]
  obtain ⟨i,_⟩ := generator_index (T := T) (a := a) (v := .atom a) (Iso.refl (T.L a))
  choose c hc using fun n =>
    basis_scalar (T := T) (a := a) (v := .atom a) (Iso.refl (T.L a)) (G n) i
  have ht : Bdd (fun n => (c n : k)) := by
    apply Bdd.integral
    filter_upwards [D.identity_value a] with n hn
    let B := T.basis (G n) (.atom a) (.atom a)
    let e : T.hom (.atom a) (.atom a) := ⟨1,Maps.ident _⟩
    have eq : B i = (c n : k) • e := Subtype.ext (hc n)
    have h := (coordinate (localValue p) B).unit i
    rw [eq,(coordinate (localValue p) B).norm.smul,show coordNorm (localValue p) B e = 0 from hn,
      add_zero] at h
    exact h.ge
  have h := hu.smul ht
  refine (h.coords i).congr (Eventually.of_forall fun n => ?_)
  let B := T.basis (G n) (.atom a) (.atom a)
  have eq : (⟨(c n : k) • f n,h.mem n⟩ : T.hom (.atom a) (.atom a)) = s n • B i := by
    apply Subtype.ext
    change (c n : k) • f n = s n • (T.basis (G n) (.atom a) (.atom a) i).val
    rw [he,hc,smul_comm]
    rfl
  change B.repr ⟨(c n : k) • f n,h.mem n⟩ i = s n
  rw [eq,map_smul,Basis.repr_self,smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one]

theorem of_up (z : S → ℕ → kˣ) (a c d : S) (i : Fin (T.n (a,c,d))) :
    T.Balanced G z (.atom d) (product a c) (fun n => (T.tri G z n).u a c d i) := by
  apply (T.bounded_u G z a c d i).congr
  intro n
  simp only [weight,product,charge,inv_div]

include D in
theorem of_down (hN : N ≠ 0) (z : S → ℕ → kˣ) (a c d : S) (i : Fin (T.n (a,c,d))) :
    T.Balanced G z (product a c) (.atom d) (fun n => (T.tri G z n).p a c d i) :=
  bounded_p z D hN a c d i

include D in
theorem ident (u : W S) : T.Balanced G z u u (fun _ => 1) :=
  of_equal (D.ident u).bound (fun _ => rfl)

theorem scaled {q : Iso (T.X u) (T.X v)} {s : ℕ → kˣ} (h : T.Scaled G u v q s)
    (he : ∀ n, s n = charge z n u / charge z n v) :
    T.Balanced G z u v (fun _ => q.f) ∧ T.Balanced G z v u (fun _ => q.g) := by
  refine ⟨h.forward.congr fun n => ?_,h.backward.congr fun n => ?_⟩
  · rw [he]
  · rw [he,inv_div]

end Balanced

namespace Weights
variable (h : T.Weights G z)

include h
theorem unit_pair : T.Balanced G z (.atom T.e) .unit (fun _ => T.eta.f) ∧
    T.Balanced G z .unit (.atom T.e) (fun _ => T.eta.g) :=
  Balanced.scaled h.unit (fun n => by simp [charge])

theorem dual_pair (a : S) :
    T.Balanced G z (.atom (T.star a)) (.dual (.atom a)) (fun _ => (T.q a).f) ∧
    T.Balanced G z (.dual (.atom a)) (.atom (T.star a)) (fun _ => (T.q a).g) :=
  Balanced.scaled (h.dual a (T.q a)) (fun n => by simp [charge,div_eq_mul_inv,mul_comm])

end Weights

end LeanK6.Simple.Data
