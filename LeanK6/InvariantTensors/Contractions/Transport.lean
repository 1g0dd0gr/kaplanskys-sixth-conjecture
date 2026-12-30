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

public import LeanK6.InvariantTensors.Contractions.Orientation
public import LeanK6.LinkInvariants.Links

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 6800
set_option maxRecDepth 6400

namespace LeanK6.Divisibility.TensorContractions
open LeanK6.IntegralTensors LeanK6.Ribbon LeanK6.GroundField LeanK6.RegularTrace
open LeanK6.TraceBounds.AntipodeTrace LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian
open Module Matrix LinkedPair
open scoped Kronecker TensorProduct

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {d : Fin n → ℕ} {e : J ≃ₐ[K] SplitAlg K d}

local notation "S" => HopfAlgebra.antipode K (A := J)

open LeanK6.Statements.Links

variable {C D : Type} {src : C → Fin n} {dst : D → Fin n}

abbrev coloring (e : J ≃ₐ[K] SplitAlg K d) (src : C → Fin n) :
    ∀ c, J →ₐ[K] Matrix (Fin ((d ∘ src) c)) (Fin ((d ∘ src) c)) K :=
  fun c => Closure.atoms e (src c)

def bends : ∀ {a b : Ends C}, Tangle C a b → List C
  | _, _, .stack f g => bends f ++ bends g
  | _, _, .beside f g => bends f ++ bends g
  | _, _, .cup c _ => [c]
  | _, _, .cap c _ => [c]
  | _, _, .wires _ => []
  | _, _, .assoc _ _ _ => []
  | _, _, .assocInv _ _ _ => []
  | _, _, .left _ => []
  | _, _, .leftInv _ => []
  | _, _, .right _ => []
  | _, _, .rightInv _ => []
  | _, _, .over _ _ => []
  | _, _, .under _ _ => []

structure Orientation (e : J ≃ₐ[K] SplitAlg K d) (src : C → Fin n) (dst : D → Fin n) where
  color : C → D
  strand : ∀ c, Strand e (src c) (dst (color c))

namespace Orientation

variable (r : Orientation e src dst)

def ends : Ends C → Ends D
  | .empty => .empty
  | .strand c o => .strand (r.color c) (direction (r.strand c).turn o)
  | .beside a b => .beside (ends a) (ends b)

def change : ∀ a, Matrix (V (d ∘ dst) (r.ends a)) (V (d ∘ src) a) K
  | .empty => (1 : Matrix Unit Unit K)
  | .strand c o => (r.strand c).map o
  | .beside a b => change a ⊗ₖ change b

theorem act_strand (e : J ≃ₐ[K] SplitAlg K d) (src : C → Fin n) (c : C) (o : Bool) :
    act (coloring e src) (.strand c o) = directed e (src c) o := by
  cases o <;> rfl

theorem equivariant (a : Ends C) :
    Rep.Hom (act (coloring e src) a) (act (coloring e dst) (r.ends a)) (r.change a) := by
  induction a with
  | empty => exact Rep.identity (Rep.unit K J)
  | strand c o =>
    change Rep.Hom (act (coloring e src) (.strand c o))
      (act (coloring e dst) (.strand (r.color c) (direction (r.strand c).turn o))) ((r.strand c).map o)
    rw [act_strand, act_strand]
    exact (r.strand c).hom o
  | beside a b ha hb => exact Rep.tensor_map _ _ _ _ ha hb

def cost (l : List C) : K := (l.map fun c => (r.strand c).sign).prod

theorem cost_nil : r.cost [] = 1 := rfl

theorem cost_single (c : C) : r.cost [c] = (r.strand c).sign := by simp [cost]

theorem cost_append (u v : List C) : r.cost (u ++ v) = r.cost u * r.cost v := by
  simp [cost]

theorem cost_unit (u : List C) : r.cost u = 1 ∨ r.cost u = -1 := by
  apply sq_eq_one_iff.mp
  induction u with
  | nil => rw [cost_nil, one_pow]
  | cons c l ih =>
    change ((r.strand c).sign * r.cost l) ^ 2 = 1
    rw [mul_pow, ih, sq_eq_one_iff.mpr (r.strand c).signed, one_mul]

theorem cost_by_color [Fintype C] [DecidableEq C] (u : List C) :
    r.cost u = ∏ c, (r.strand c).sign ^ u.count c := by
  induction u with
  | nil => simp [cost]
  | cons c l ih =>
    change (r.strand c).sign * r.cost l = _
    rw [ih]
    simp only [List.count_cons, pow_add, Finset.prod_mul_distrib, pow_ite, pow_zero, pow_one]
    simp [mul_comm]

private theorem inverse_shift {X Y X' Y' : Type}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    [DecidableEq X] [DecidableEq Y] [DecidableEq X'] [DecidableEq Y']
    (a : X ≃ Y) (b : X' ≃ Y') {F : Matrix X' X K} {G : Matrix Y' Y K}
    (h : G * Rep.shift K a = Rep.shift K b * F) :
    F * Rep.shift K a.symm = Rep.shift K b.symm * G := by
  calc
    _ = Rep.shift K b.symm * (Rep.shift K b * F) * Rep.shift K a.symm := by
      rw [← Matrix.mul_assoc, Rep.shift_shift, Matrix.one_mul]
    _ = _ := by
      rw [← h, Matrix.mul_assoc, Matrix.mul_assoc, show Rep.shift K a * Rep.shift K a.symm = 1 from Rep.shift_shift a.symm, Matrix.mul_one]

variable (T : Crossing K J) (hs : Function.Involutive (HopfAlgebra.antipode K (A := J)))

private theorem make_cup (c : D) (u v : Bool) (h : v = !u) :
    ∃ g : Tangle D .empty (.beside (.strand c u) (.strand c v)),
      value (coloring e dst) T hs g = Rep.up K (Fin (d (dst c))) := by
  subst v
  exact ⟨.cup _ _, rfl⟩

private theorem make_cap (c : D) (u v : Bool) (h : v = !u) :
    ∃ g : Tangle D (.beside (.strand c v) (.strand c u)) .empty,
      value (coloring e dst) T hs g = Rep.down K (Fin (d (dst c))) := by
  subst v
  exact ⟨.cap _ _, rfl⟩


theorem transport {a b : Ends C} (f : Tangle C a b) :
    ∃ g : Tangle D (r.ends a) (r.ends b), r.change b * value (coloring e src) T hs f =
      r.cost (bends f) • (value (coloring e dst) T hs g * r.change a) := by
  induction f with
  | wires a =>
    refine ⟨.wires _, ?_⟩
    rw [value, value, bends, cost_nil, one_smul, Matrix.mul_one, Matrix.one_mul]
  | stack f g hf hg =>
    obtain ⟨f',hf'⟩ := hf
    obtain ⟨g',hg'⟩ := hg
    refine ⟨.stack f' g', ?_⟩
    rw [value, value, bends, cost_append, ← Matrix.mul_assoc, hg', Matrix.smul_mul,
      Matrix.mul_assoc, hf', Matrix.mul_smul, smul_smul, mul_comm, Matrix.mul_assoc]
  | beside f g hf hg =>
    obtain ⟨f',hf'⟩ := hf
    obtain ⟨g',hg'⟩ := hg
    refine ⟨.beside f' g', ?_⟩
    rw [value, value, bends, cost_append, change, change,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hf', hg',
      Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  | assoc a b c =>
    refine ⟨.assoc (r.ends a) (r.ends b) (r.ends c), ?_⟩
    rw [bends, cost_nil, one_smul]
    exact Rep.assoc_natural (r.change a) (r.change b) (r.change c)
  | assocInv a b c =>
    refine ⟨.assocInv (r.ends a) (r.ends b) (r.ends c), ?_⟩
    rw [bends, cost_nil, one_smul]
    exact inverse_shift _ _ (Rep.assoc_natural (r.change a) (r.change b) (r.change c))
  | left a =>
    refine ⟨.left (r.ends a), ?_⟩
    rw [bends, cost_nil, one_smul]
    exact (left_shift (r.change a)).symm
  | leftInv a =>
    refine ⟨.leftInv (r.ends a), ?_⟩
    rw [bends, cost_nil, one_smul]
    exact inverse_shift _ _ (left_shift (r.change a)).symm
  | right a =>
    refine ⟨.right (r.ends a), ?_⟩
    rw [bends, cost_nil, one_smul]
    exact (right_shift (r.change a)).symm
  | rightInv a =>
    refine ⟨.rightInv (r.ends a), ?_⟩
    rw [bends, cost_nil, one_smul]
    exact inverse_shift _ _ (right_shift (r.change a)).symm
  | over a b =>
    refine ⟨.over (r.ends a) (r.ends b), ?_⟩
    rw [bends, cost_nil, one_smul]
    exact (Rep.natural T _ _ _ _ (r.equivariant a) (r.equivariant b)).symm
  | under a b =>
    refine ⟨.under (r.ends a) (r.ends b), ?_⟩
    rw [bends, cost_nil, one_smul]
    exact (Rep.natural (T.reverse hs) _ _ _ _ (r.equivariant a) (r.equivariant b)).symm
  | cup c o =>
    obtain ⟨g,hg⟩ := make_cup (dst := dst) T hs (r.color c) _ _ (opposite_direction (r.strand c).turn o)
    refine ⟨g, ?_⟩
    let V₁ := Fin (d (dst (r.color c)))
    let A : Matrix (V₁ × V₁) Unit K := value (coloring e dst) T hs g
    change A = Rep.up K V₁ at hg
    change ((r.strand c).map o ⊗ₖ (r.strand c).map (!o)) * Rep.up K (Fin (d (src c))) =
      r.cost [c] • (A * (1 : Matrix Unit Unit K))
    rw [hg, Matrix.mul_one, cost_single, (r.strand c).cup]
  | cap c o =>
    obtain ⟨g,hg⟩ := make_cap (dst := dst) T hs (r.color c) _ _ (opposite_direction (r.strand c).turn o)
    refine ⟨g, ?_⟩
    let V₁ := Fin (d (dst (r.color c)))
    let A : Matrix Unit (V₁ × V₁) K := value (coloring e dst) T hs g
    change A = Rep.down K V₁ at hg
    change (1 : Matrix Unit Unit K) * Rep.down K (Fin (d (src c))) =
      r.cost [c] • (A * ((r.strand c).map (!o) ⊗ₖ (r.strand c).map o))
    rw [hg, Matrix.one_mul, cost_single, (r.strand c).cap, smul_smul, ← pow_two,
      sq_eq_one_iff.mpr (r.strand c).signed, one_smul]

theorem closed (f : Tangle C .empty .empty) :
    ∃ g : Tangle D .empty .empty,
      value (coloring e src) T hs f () () =
        r.cost (bends f) * value (coloring e dst) T hs g () () := by
  obtain ⟨g,hg⟩ := r.transport T hs f
  refine ⟨g, ?_⟩
  have entry (A B : Matrix Unit Unit K) (s : K)
      (h : (1 : Matrix Unit Unit K) * A = s • (B * 1)) : A () () = s * B () () := by
    rw [Matrix.one_mul, Matrix.mul_one] at h
    exact congrArg (fun M => M () ()) h
  exact entry _ _ _ hg


section Counts
variable [DecidableEq C]

def incoming (c : C) : Ends C → ℕ
  | .empty => 0
  | .strand i o => if i = c ∧ o = false then 1 else 0
  | .beside a b => incoming c a + incoming c b

theorem bend_parity {a b : Ends C} (f : Tangle C a b) (c : C) :
    (bends f).count c % 2 = (incoming c a + incoming c b) % 2 := by
  induction f with
  | cup i o | cap i o =>
    cases o <;> by_cases h : i = c <;> simp [bends, incoming, h]
  | stack f g hf hg | beside f g hf hg =>
    simp only [bends, List.count_append, incoming]
    omega
  | _ =>
    simp only [bends, List.count_nil, incoming]
    omega

theorem closed_sign (f : Tangle C .empty .empty) (c : C) :
    (r.strand c).sign ^ (bends f).count c = 1 := by
  have hp : Even ((bends f).count c) := Nat.even_iff.mpr (bend_parity f c)
  rcases (r.strand c).signed with h | h
  · rw [h, one_pow]
  · rw [h, hp.neg_one_pow]

include r in
theorem closed_evaluation [Fintype C] (f : Tangle C .empty .empty) :
    ∃ g : Tangle D .empty .empty,
      value (coloring e src) T hs f () () = value (coloring e dst) T hs g () () := by
  obtain ⟨g,hg⟩ := r.closed T hs f
  refine ⟨g, ?_⟩
  rw [hg, cost_by_color, Finset.prod_eq_one (fun i _ => r.closed_sign f i), one_mul]

end Counts

include r in
theorem oriented_link [CharZero K] [∀ i, NeZero (d i)] [Fintype C] (L : FramedLink C) :
    ∃ M : FramedLink D, L.value (coloring e src) T hs e = M.value (coloring e dst) T hs e := by
  classical
  obtain ⟨f⟩ := L
  obtain ⟨g,hg⟩ := r.closed_evaluation T hs f
  exact ⟨Quot.mk _ g, hg⟩

end Orientation

variable (e : J ≃ₐ[K] SplitAlg K d) (T : Crossing K J)
    (hs : Function.Involutive (HopfAlgebra.antipode K (A := J)))
    [CharZero K] [∀ i, NeZero (d i)]

theorem link_on_representatives (L : FramedLink (Fin n)) :
    ∃ M : FramedLink (Representatives e),
      L.value (Closure.atoms e) T hs e = M.value (coloring e Subtype.val) T hs e := by
  classical
  choose j w hw using choose_strand e hs
  let r : Orientation e (id : Fin n → Fin n) (@Subtype.val _ (IsRepresentative e)) := ⟨j,w⟩
  exact r.oriented_link T hs L

theorem forget_representatives (L : FramedLink (Representatives e)) :
    ∃ M : FramedLink (Fin n),
      L.value (coloring e Subtype.val) T hs e = M.value (Closure.atoms e) T hs e := by
  classical
  let r : Orientation e (@Subtype.val _ (IsRepresentative e)) (id : Fin n → Fin n) :=
    ⟨Subtype.val, fun i => Strand.keep e i.val⟩
  exact r.oriented_link T hs L

end LeanK6.Divisibility.TensorContractions
end
