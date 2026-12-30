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

public import LeanK6.InvariantTensors.Contractions.Balance

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Reordering the mixed action to the product-GL commutant (§5.3)

The two port sets need not have the same decomposition by operation. We reindex each
product independently to the same product of tensor powers. The entries of an
invariant restriction are then the entries of a matrix commuting with these actions.
-/
noncomputable section

namespace LeanK6.IntegralTensors
namespace Permutation.Frame

variable {n : ℕ} (F : Frame n) (K : Type*)

abbrev Family := ∀ c : Fin F.factors, Matrix (Fin (F.rank c)) (Fin (F.rank c)) K

variable {K} [CommSemiring K]

def powers (L : F.Family K) : Matrix F.Word F.Word K :=
  Matrix.of fun u v => ∏ c, ∏ i, L c (u c i) (v c i)

theorem powers_mul (L M : F.Family K) :
    F.powers (fun c => L c * M c) = F.powers L * F.powers M := by
  ext x y
  simp only [powers,Matrix.of_apply,Matrix.mul_apply,Fintype.prod_sum,Finset.prod_mul_distrib]

theorem powers_one : F.powers (fun _ => (1 : Matrix _ _ K)) = 1 := by
  ext x y
  simp only [powers,Matrix.of_apply,Matrix.one_apply,Finset.prod_boole,Finset.mem_univ,
    forall_const,← funext_iff]

end Permutation.Frame

namespace Orbit
open LeanK6.GroundField Permutation

variable {I J K : Type*} [Field K] {d : I → ℕ} {s t : J → List I} {r n : ℕ}
  {j : Fin r → J} {F : Frame n} {p : ℕ} [Fact p.Prime]

def restrictFamily (e : Fin F.factors ≃ I) (h : ∀ c, F.rank c = d (e c))
    (L : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) : F.Family K :=
  fun c => (L (e c)).submatrix (finCongr (h c)) (finCongr (h c))

omit [Field K] in
theorem restrict_entry (L : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K)
    {i j : I} (he : i = j) {m : ℕ} (h : m = d i) (h' : m = d j) (x y : Fin m) :
    L i (finCongr h x) (finCongr h y) = L j (finCongr h' x) (finCongr h' y) := by
  subst j
  rfl

theorem unpack_powers (e : Fin F.factors ≃ I) (h : ∀ c, F.rank c = d (e c))
    (L : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K)
    (o : Position F ≃ Port s j) (hc : ∀ z, label s j (o z) = e z.1)
    (hd : ∀ z, F.rank z.1 = d (label s j (o z))) (u v : F.Word) :
    (∏ i, ∏ l, L ((s (j i)).get l) (unpack d s j F o hd u ⟨i,l⟩)
      (unpack d s j F o hd v ⟨i,l⟩)) =
      F.powers (restrictFamily (F := F) e h L) u v := by
  let a (x : Port s j) := L (label s j x) (unpack d s j F o hd u x) (unpack d s j F o hd v x)
  change (∏ i, ∏ l, a ⟨i,l⟩) = _
  rw [← Fintype.prod_sigma a,← o.prod_comp,Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun c _ => Finset.prod_congr rfl fun l _ => ?_
  simp only [a,unpack,Equiv.trans_apply,Equiv.piCongr_apply_apply]
  exact restrict_entry L (hc ⟨c,l⟩) (hd ⟨c,l⟩) (h c) (u c l) (v c l)

namespace Placement
variable (B : Placement d s t j F)

def actionAt (g : IntegralGauge p d) (b : Bool) : F.Family (PadicAlgCl p) :=
  restrictFamily B.color B.dim (fun i => matrixAt d g.val i b)

theorem actionAt_inv (g : IntegralGauge p d) :
    F.powers (B.actionAt g true) * F.powers (B.actionAt g false) = 1 := by
  rw [← Frame.powers_mul,← F.powers_one]
  congr 1
  funext c
  unfold actionAt restrictFamily
  rw [Matrix.submatrix_mul_equiv,
    show matrixAt d g.val (B.color c) true * matrixAt d g.val (B.color c) false = 1
      from g.property.1 _ true]
  simp

theorem mixed_product (g : IntegralGauge p d) (a b c e : F.Word) :
    (∏ i, block d s t g (j i) (B.mixed (a,b) i) (B.mixed (c,e) i)) =
      F.powers (B.actionAt g true) a c * F.powers (B.actionAt g false) e b := by
  simp only [block,Finset.prod_mul_distrib]
  exact congrArg₂ (· * ·)
    (unpack_powers B.color B.dim (fun i => matrixAt d g.val i true) B.outputs
      B.out_label (fun z => by rw [B.out_label,B.dim]) a c)
    (unpack_powers B.color B.dim (fun i => matrixAt d g.val i false) B.inputs
      B.in_label (fun z => by rw [B.in_label,B.dim]) e b)

theorem conjugated {T : Slice d s t j → PadicAlgCl p} (h : Invariant d s t j T)
    (g : IntegralGauge p d) :
    F.powers (B.actionAt g false) * B.reordered T * F.powers (B.actionAt g true)
       = B.reordered T := by
  ext e c
  have hv := h g (B.mixed (c,e))
  rw [← B.mixed.sum_comp,Fintype.sum_prod_type] at hv
  simp only [Matrix.mul_apply,Finset.sum_mul,reordered,Matrix.of_apply]
  refine Eq.trans ?_ hv
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mixed_product]
  ac_rfl

theorem commutes {T : Slice d s t j → PadicAlgCl p} (h : Invariant d s t j T)
    (g : IntegralGauge p d) :
    Commute (B.reordered T) (F.powers (B.actionAt g true)) := by
  have he := congrArg (F.powers (B.actionAt g true) * ·) (B.conjugated h g)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,B.actionAt_inv,Matrix.one_mul] at he
  exact he

end Placement
end Orbit
end LeanK6.IntegralTensors
