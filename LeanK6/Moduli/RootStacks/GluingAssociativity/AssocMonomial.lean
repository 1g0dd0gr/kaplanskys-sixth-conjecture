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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocPatterns

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree Moduli.Grafted
open LeanK6.PeriodMaps.Spheres
open Finset

namespace Refinement

variable {m t s n a r : ℕ}
variable {C C' : Tree t} {D D' : Tree s} {G G' : Tree n} {J : Join t s n a}
variable {T T' : Tree m} {M : Type} [CommGroup M]

namespace Plan

variable {ι : Type} {d : ι → ℕ} {P Q U : Plan d n}
    {T : ∀ i, Tree (d i)} {w : ∀ i, ArrayAt (d i) M}

theorem uniform (P : Plan d n) (b : ∀ i, Uniform (T i) (w i)) :
    Uniform (P.tree T) (P.array w) := by
  induction P with
  | leaf i => exact b i
  | fork J p q hp hq => exact Uniform.combine (grafted J _ _) hp hq

theorem records [∀ i, Fact (2 ≤ d i)] [hn : Fact (2 ≤ n)] (P : Plan d n)
    {f : ∀ i, Index (d i) → M} (b : ∀ i, Uniform (T i) (w i))
    (v : ∀ i, Records (T i) (w i) (f i)) : Records (P.tree T) (P.array w) (P.slots f) := by
  revert hn
  induction P with
  | leaf i => intro; exact v i
  | fork J p q hp hq =>
    intro
    exact records_join (grafted J _ _) (p.uniform b) (q.uniform b) hp hq

theorem Same.slots [∀ i, Fact (2 ≤ d i)] [Fact (2 ≤ n)] (e : Same P Q)
    (T : ∀ i, Tree (d i)) (f : ∀ i, Index (d i) → M) :
    Agree (P.tree T) (P.slots f) (Q.slots f) :=
  let w := fun i => spread (T i) (f i)
  let b : ∀ i, Uniform (T i) (w i) := fun i => spread_uniform (T i) (f i)
  let v : ∀ i, Records (T i) (w i) (f i) := fun i => spread_records (T i) (f i)
  compare_weights (e.tree T) (P.uniform b) (e.array w) (P.records b v) (Q.records b v)

section
variable {L N : Type} [CommMonoid L] [CommMonoid N]

theorem slots_map (P : Plan d n) (f : ∀ i, Index (d i) → L) (g : L →* N) :
    g ∘ P.slots f = P.slots (fun i => g ∘ f i) := by
  induction P with
  | leaf i => rfl
  | fork J p q hp hq =>
    funext k
    rw [Function.comp_apply,slots,slots,weaveSlots,Role.map,hp,hq]
    rfl

theorem slots_mul (P : Plan d n) (f g : ∀ i, Index (d i) → L) :
    P.slots (fun i k => f i k * g i k) = fun k => P.slots f k * P.slots g k := by
  induction P with
  | leaf i => rfl
  | fork J p q hp hq =>
    funext k
    rw [slots,slots,slots,weaveSlots,weaveSlots,weaveSlots,hp,hq,Role.mul]

theorem slots_one (P : Plan d n) : P.slots (fun _ _ => (1 : L)) = fun _ => 1 := by
  induction P with
  | leaf i => rfl
  | fork J p q hp hq =>
    funext k
    rw [slots,weaveSlots,hp,hq,Role.one]

theorem slots_val (P : Plan d n) (f : ∀ i, Index (d i) → Lˣ) (k : Index n) :
    (↑(P.slots f k) : L) = P.slots (fun i j => (f i j : L)) k :=
  congrFun (P.slots_map f (Units.coeHom L)) k

end


theorem Same.scalar [∀ i, Fact (2 ≤ d i)] [Fact (2 ≤ n)] {R : Type} [CommRing R]
    [Algebra ℂ R] (e : Same P Q) (T : ∀ i, Tree (d i)) (f : ∀ i, Index (d i) → R)
    (k : Index n) (a : Live (P.tree T) k) :
    P.slots f k = Q.slots f k := by
  let I := Σ i, Index (d i)
  let A := MvPolynomial I ℂ
  let K := FractionRing A
  let l : A →+* K := algebraMap A K
  have il : Function.Injective l := IsFractionRing.injective A K
  let x : ∀ i, Index (d i) → A := fun i j => X ⟨i,j⟩
  let v : ∀ i, Index (d i) → Kˣ := fun i j =>
    Units.mk0 (l (x i j)) (fun h => X_ne_zero _ (il (h.trans (map_zero l).symm)))
  have h : P.slots x k = Q.slots x k := by
    apply il
    refine (congrFun (P.slots_map x l.toMonoidHom) k).trans ?_
    refine Eq.trans ?_ (congrFun (Q.slots_map x l.toMonoidHom) k).symm
    exact (P.slots_val v k).symm.trans ((congrArg Units.val (e.slots T v k a)).trans (Q.slots_val v k))
  let g : A →+* R := (aeval (R:=ℂ) (fun z : I => f z.1 z.2)).toRingHom
  have w : (fun i => g.toMonoidHom ∘ x i) = f := by
    funext i j
    exact aeval_X _ _
  have d := (congrFun (P.slots_map x g.toMonoidHom) k).symm.trans
    ((congrArg g h).trans (congrFun (Q.slots_map x g.toMonoidHom) k))
  rwa [w] at d

end Plan

end Refinement

end LeanK6.Divisibility.RootAlgebra.Sew
end
