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

public import LeanK6.Moduli.NormalizedBoundary.Components

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Normalization
open scoped Classical

namespace Pieces
variable {R S ι : Type} [CommRing R] [CommRing S] (I : ι → Ideal R)

def diagonal : R →+* Pieces I := RingHom.pi fun i => Ideal.Quotient.mk (I i)

theorem diagonal_apply (a : R) (i : ι) : diagonal I a i = Ideal.Quotient.mk (I i) a := rfl

def delta (i : ι) : Pieces I := fun j => if j = i then 1 else 0

theorem delta_self (i : ι) : delta I i i = 1 := ite_eq_left rfl

theorem delta_other {i j : ι} (h : i ≠ j) : delta I i j = 0 := ite_eq_right (Ne.symm h)

theorem delta_mul {i : ι} {a b : Pieces I} (h : a i = b i) :
    delta I i * a = delta I i * b := by
  funext j
  rw [Pi.mul_apply,Pi.mul_apply]
  by_cases p : i = j
  · subst j
    rw [h]
  rw [delta_other I p,zero_mul,zero_mul]

theorem delta_idem (i : ι) : delta I i * delta I i = delta I i :=
  (delta_mul I (a:=delta I i) (b:=1) (delta_self I i)).trans (mul_one _)

theorem delta_orthogonal (i j : ι) (h : i ≠ j) : delta I i * delta I j = 0 :=
  (delta_mul I (a:=delta I j) (b:=0) (delta_other I (Ne.symm h))).trans (mul_zero _)

variable [Fintype ι]

theorem delta_total : ∑ i, delta I i = 1 := by
  funext j
  rw [Finset.sum_apply]
  simp [delta]

def components (g : Pieces I →+* S) : Components ι S where
  val i := g (delta I i)
  idem i := by rw [← map_mul,delta_idem]
  orthogonal i j h := by rw [← map_mul,delta_orthogonal I i j h,map_zero]
  total := by rw [← map_sum,delta_total,map_one]

theorem components_apply (g : Pieces I →+* S) (i : ι) :
    (components I g).val i = g (delta I i) := rfl

theorem components_eq_oneAt_iff (g : Pieces I →+* S) (i : ι) :
    components I g = Components.oneAt S i ↔ ∀ a : Pieces I, a i = 0 → g a = 0 := by
  rw [Components.oneAt_iff,components_apply]
  constructor
  · intro h a ha
    have k := delta_mul I (a:=a) (b:=0) ha
    rw [mul_zero] at k
    rw [← one_mul (g a),← h,← map_mul,k,map_zero]
  intro h
  have k := h (delta I i - 1) (by rw [Pi.sub_apply,delta_self,Pi.one_apply,sub_self])
  rw [map_sub,map_one] at k
  exact sub_eq_zero.mp k

variable (f : R →+* S)

abbrev Over := {g : Pieces I →+* S // g.comp (diagonal I) = f}

abbrev Admissible := {e : Components ι S // ∀ i, ∀ a ∈ I i, e.val i * f a = 0}

def select (g : Over I f) : Admissible I f :=
  ⟨components I g.val,by
    intro i a ha
    have k := delta_mul I (i:=i) (a:=diagonal I a) (b:=0)
      (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
    rw [mul_zero] at k
    have he : g.val (diagonal I a) = f a := DFunLike.congr_fun g.property a
    rw [components_apply,← he,← map_mul,k,map_zero]⟩

variable (e : Admissible I f)

def assembleValue (a : Pieces I) : S :=
  ∑ i, e.val.val i * f (Ideal.Quotient.mk_surjective (a i)).choose

theorem assembleValue_eq (a : Pieces I) (u : ι → R)
    (hu : ∀ i, Ideal.Quotient.mk (I i) (u i) = a i) :
    assembleValue I f e a = ∑ i, e.val.val i * f (u i) := by
  refine Finset.sum_congr rfl fun i _ => sub_eq_zero.mp ?_
  rw [← mul_sub,← map_sub]
  apply e.property
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub,(Ideal.Quotient.mk_surjective (a i)).choose_spec,hu i,sub_self]

theorem assembleValue_diagonal (a : R) : assembleValue I f e (diagonal I a) = f a := by
  rw [assembleValue_eq I f e (diagonal I a) (fun _ => a) (fun _ => rfl),← Finset.sum_mul,
    e.val.total,one_mul]

def assemble : Over I f :=
  let g : Pieces I →+* S := {
    toFun := assembleValue I f e
    map_zero' := by
      rw [← map_zero (diagonal I),assembleValue_diagonal,map_zero]
    map_one' := by
      rw [← map_one (diagonal I),assembleValue_diagonal,map_one]
    map_add' a b := by
      choose u hu using fun i => Ideal.Quotient.mk_surjective (a i)
      choose v hv using fun i => Ideal.Quotient.mk_surjective (b i)
      rw [assembleValue_eq I f e a u hu,assembleValue_eq I f e b v hv,
        assembleValue_eq I f e _ (fun i => u i + v i) (by
          intro i
          rw [map_add,hu,hv,Pi.add_apply]),← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [map_add,mul_add]
    map_mul' a b := by
      choose u hu using fun i => Ideal.Quotient.mk_surjective (a i)
      choose v hv using fun i => Ideal.Quotient.mk_surjective (b i)
      rw [assembleValue_eq I f e a u hu,assembleValue_eq I f e b v hv,
        assembleValue_eq I f e _ (fun i => u i * v i) (by
          intro i
          rw [map_mul,hu,hv,Pi.mul_apply]),Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum,Finset.sum_eq_single i]
      · rw [mul_mul_mul_comm (e.val.val i) (f (u i)),e.val.idem,map_mul]
      · intro j _ h
        rw [mul_mul_mul_comm (e.val.val i) (f (u i)),e.val.orthogonal i j (Ne.symm h),zero_mul]
      · exact fun h => (h (Finset.mem_univ _)).elim }
  ⟨g,RingHom.ext (assembleValue_diagonal I f e)⟩

theorem assemble_apply (a : Pieces I) (u : ι → R)
    (hu : ∀ i, Ideal.Quotient.mk (I i) (u i) = a i) :
    (assemble I f e).val a = ∑ i, e.val.val i * f (u i) :=
  assembleValue_eq I f e a u hu

theorem select_assemble : select I f (assemble I f e) = e := by
  apply Subtype.ext
  apply Components.ext
  intro i
  change (assemble I f e).val (delta I i) = e.val.val i
  rw [assemble_apply I f e _ (fun j => if j = i then 1 else 0) (by
    intro j
    by_cases h : j = i <;> simp [delta,h])]
  simp

theorem assemble_select (g : Over I f) : assemble I f (select I f g) = g := by
  apply Subtype.ext
  apply RingHom.ext
  intro a
  choose u hu using fun i => Ideal.Quotient.mk_surjective (a i)
  rw [assemble_apply I f _ a u hu,← one_mul (g.val a),← (select I f g).val.total,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have k := delta_mul I (i:=i) (a:=diagonal I (u i)) (b:=a) (hu i)
  have he : g.val (diagonal I (u i)) = f (u i) := DFunLike.congr_fun g.property (u i)
  change g.val (delta I i) * f (u i) = g.val (delta I i) * g.val a
  rw [← he,← map_mul,← map_mul,k]

def points : Over I f ≃ Admissible I f where
  toFun := select I f
  invFun := assemble I f
  left_inv := assemble_select I f
  right_inv := select_assemble I f

end Pieces

end LeanK6.Divisibility.RootAlgebra.Normalization
end
