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

public import LeanK6.Moduli.RootStacks.Equations.Transport
public import LeanK6.Moduli.RootStacks.Equations.Finite
public import LeanK6.Moduli.RootStacks.Equations.AdjoiningRoots

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
variable {m r : ℕ} {T : Tree m}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

namespace Frame

variable {U : Tree m} [Fact (2 ≤ m)] [NeZero r]

theorem norm_exists (x : Frame T r R) (p : Coarse U R)
    (h : x.base.Common p) (u : Index m → Rˣ)
    (e : ∀ k, u k ^ r = h.weight Fact.out k * (x.coeff k)⁻¹) :
    ∃ y : Slice U r R, Nonempty (Transport y.frame x) := by
  let w (k : Index m) := (↑(u k)⁻¹ : R) * x.sectionVal k
  have l (k : Index m) : x.coeff k * u k ^ r = h.weight Fact.out k := by
    rw [e,mul_comm,inv_mul_cancel_right]
  have key (k : Index m) : w k ^ r = p.sectionAt k := by
    unfold w
    apply (h.weight Fact.out k).isUnit.mul_right_inj.mp
    rw [h.weight_section,← x.power,← l,Units.val_mul,Units.val_pow_eq_pow_val,
      mul_assoc,← mul_pow,← mul_assoc,Units.mul_inv,one_mul]
  let y : Slice U r R := ⟨p.shape,fun V => w (.inr (cut V)),by
    rw [show (fun V => w (.inr (cut V)) ^ r) = p.normal from funext fun V =>
      (key _).trans (p.section_node V)];exact p.admissible⟩
  have b : x.base.Common y.frame.base := by
    have a : y.frame.base = p := Coarse.ext rfl (funext fun V =>
      (key (.inr (cut V))).trans (p.section_node V))
    rw [a]
    exact h
  have off (D : Cut m) (o : D.val ∉ U.vertices) :
      (x.coeff (.inr D) : R) * x.sectionVal (.inr D) ^ r = (h.weight Fact.out (.inr D) : R) := by
    rw [x.power,← h.weight_section Fact.out,p.section_outside _ o,mul_one]
  have z (D : Cut m) (o : D.val ∉ U.vertices) : IsUnit (x.sectionVal (.inr D)) :=
    (isUnit_pow_iff (NeZero.ne r)).mp (IsUnit.mul_iff.mp
      (show IsUnit ((x.coeff (.inr D) : R) * x.sectionVal (.inr D) ^ r) from by
        rw [off D o];exact Units.isUnit _)).2
  let s : Index m → Rˣ := Sum.elim (fun i => u (.inl i)) fun D =>
    if o : D.val ∈ U.vertices then u (.inr D) else (z D o).unit
  have lin (k : Index m) : x.coeff k * s k ^ r = b.weight Fact.out k * y.frame.coeff k := by
    change _ = h.weight Fact.out k * 1
    rw [mul_one]
    rcases k with i|D
    · exact l _
    simp only [s,Sum.elim_inr]
    split
    next => exact l _
    next o => exact Units.ext ((congrArg (fun v => (x.coeff (.inr D) : R) * v)
      (Units.val_pow_eq_pow_val _ _)).trans (off D o))
  have sec (k : Index m) : (s k : R) * y.sectionVal k = x.sectionVal k := by
    rcases k with i|D
    · change _ * (0 : R) = _
      rw [x.mark,mul_zero]
    simp only [s,Sum.elim_inr]
    split
    next o =>
      change _ * y.sectionVal (.inr (cut (D.strand o))) = _
      rw [Slice.section_node]
      change (u (.inr D) : R) * w (.inr D) = _
      unfold w
      rw [← mul_assoc,Units.mul_inv,one_mul]
    next o =>
      rw [Slice.section_outside _ _ o,mul_one]
      rfl
  exact ⟨y,⟨(show Transport x y.frame from ⟨b,s,lin,sec⟩).inverse⟩⟩

omit [Fact (2 ≤ m)] [NeZero r] in
theorem change_tree (x : Frame T r R) : x.base.Meets (tree (index T)) := by
  refine overlap_iff.mpr fun i j h k e => ?_
  rw [tree_join] at e
  exact overlap_iff.mp x.base.meets_self i j h k e

theorem exists_normalizer (x : Frame T r R) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B) (f : R →ₐ[ℂ] B),
      Function.Injective f ∧ f.toRingHom.Finite ∧ f.toRingHom.Etale ∧
      ∃ y : Slice (tree (index T)) r B, Nonempty (Transport y.frame (x.push f.toRingHom)) := by
  let p := x.base.move (tree (index T)) x.change_tree
  have h : x.base.Common p := ⟨x.change_tree,rfl⟩
  let B := AdjoiningRoots.cover r fun k => h.weight Fact.out k * (x.coeff k)⁻¹
  refine ⟨B.A,inferInstance,inferInstance,B.ι,B.injective,B.finite,B.etale,
    norm_exists _ _ (h.push B.ι.toRingHom) B.root ?_⟩
  intro k
  change B.root k ^ r = (h.push B.ι.toRingHom).weight Fact.out k *
    (Units.map B.ι.toRingHom.toMonoidHom (x.coeff k))⁻¹
  rw [← h.weight_push,← map_inv,← map_mul]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,B.power]
  rfl

end Frame

end LeanK6.Divisibility.RootAlgebra
end
