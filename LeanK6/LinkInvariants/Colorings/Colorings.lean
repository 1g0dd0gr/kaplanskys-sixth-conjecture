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

public import LeanK6.LinkInvariants.Colorings.Summands

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7400

namespace LeanK6.Divisibility.Colors
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian
open LeanK6.Ribbon LeanK6.Statements LeanK6.Statements.Links
open Matrix
open scoped Kronecker

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {d : Fin n → ℕ} {C : Type} {N : C → ℕ}

structure Colorings (a b : Ends (Fin n)) where
  labelings : Code.Carrier
  diagram : labelings.base → Tangle (Fin n) a b

namespace Colorings

variable {a b u v : Ends (Fin n)}

def none : Colorings a b := ⟨{ base := Empty }, Empty.elim⟩

def one (t : Tangle (Fin n) a b) : Colorings a b := ⟨{ base := Unit }, fun _ => t⟩

def stack {L : Code.Carrier} {mid : L.base → Ends (Fin n)}
    (f : ∀ i, Colorings a (mid i)) (g : ∀ i, Colorings (mid i) b) : Colorings a b :=
  ⟨{ base := Σ i, (f i).labelings.base × (g i).labelings.base },
   fun z => .stack ((f z.1).diagram z.2.1) ((g z.1).diagram z.2.2)⟩

def beside (f : Colorings a b) (g : Colorings u v) : Colorings (a.beside u) (b.beside v) :=
  ⟨{ base := f.labelings.base × g.labelings.base },
   fun z => .beside (f.diagram z.1) (g.diagram z.2)⟩

variable (ρ : J ≃ₐ[K] SplitAlg K d) (T : Crossing K J)
    (hs : Function.Involutive (HopfAlgebra.antipode K (A := J)))

def sum (f : Colorings a b) : Matrix (V d b) (V d a) K :=
  ∑ i, Links.value (Code.simple ρ) T hs (f.diagram i)

theorem sum_none : sum ρ T hs (none : Colorings a b) = 0 := by
  change ∑ i : Empty, Links.value (Code.simple ρ) T hs (a := a) (b := b) (Empty.elim i) = 0
  simp

theorem sum_one (t : Tangle (Fin n) a b) :
    sum ρ T hs (one t) = Links.value (Code.simple ρ) T hs t := by
  exact Fintype.sum_unique (ι := Unit) (fun _ => Links.value (Code.simple ρ) T hs t)

theorem sum_stack {L : Code.Carrier} {mid : L.base → Ends (Fin n)}
    (f : ∀ i, Colorings a (mid i)) (g : ∀ i, Colorings (mid i) b) :
    sum ρ T hs (stack f g) = ∑ i, sum ρ T hs (g i) * sum ρ T hs (f i) := by
  change ∑ i : Σ i, (f i).labelings.base × (g i).labelings.base,
    Links.value (Code.simple ρ) T hs (.stack ((f i.1).diagram i.2.1) ((g i.1).diagram i.2.2)) = _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Fintype.sum_prod_type, sum, sum, Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.sum_mul]
  rfl

theorem sum_beside (f : Colorings a b) (g : Colorings u v) :
    sum ρ T hs (beside f g) = sum ρ T hs f ⊗ₖ sum ρ T hs g :=
  sum_tensor (fun i => Links.value (Code.simple ρ) T hs (f.diagram i))
    (fun j => Links.value (Code.simple ρ) T hs (g.diagram j))

end Colorings

variable {ρ : J ≃ₐ[K] SplitAlg K d} {P : ∀ c, J →ₐ[K] Matrix (Fin (N c)) (Fin (N c)) K}
    (S : ∀ c, Summands ρ (P c))

def matchEnd {a : Ends (Fin n)} {b : Ends C} (k : Index S b)
    (g : Tangle (Fin n) a (simple S b k)) (j : Index S b) : Colorings a (simple S b j) :=
  if h : k = j then h ▸ Colorings.one g else Colorings.none

def cups (c : C) (o : Bool) (i j : (S c).copies.base) :
    Colorings .empty ((Ends.strand ((S c).color i) o).beside (.strand ((S c).color j) (!o))) :=
  if h : i = j then h ▸ Colorings.one (.cup ((S c).color i) o) else Colorings.none

def caps (c : C) (o : Bool) (i j : (S c).copies.base) :
    Colorings ((Ends.strand ((S c).color i) (!o)).beside (.strand ((S c).color j) o)) .empty :=
  if h : i = j then h ▸ Colorings.one (.cap ((S c).color i) o) else Colorings.none

def recolor : ∀ {a b : Ends C}, Tangle C a b → (i : Index S a) → (j : Index S b) →
    Colorings (simple S a i) (simple S b j)
  | _, _, .wires a, i, j => matchEnd S (b := a) i (.wires _) j
  | _, _, .stack (b := b) f g, i, j =>
    Colorings.stack (L := choices S b) (mid := simple S b) (recolor f i) (fun k => recolor g k j)
  | _, _, .beside f g, i, j => (recolor f i.1 j.1).beside (recolor g i.2 j.2)
  | _, _, .assoc a b c, i, j =>
    matchEnd S (b := a.beside (b.beside c)) (i.1.1,i.1.2,i.2)
      (.assoc (simple S a i.1.1) (simple S b i.1.2) (simple S c i.2)) j
  | _, _, .assocInv a b c, i, j =>
    matchEnd S (b := (a.beside b).beside c) ((i.1,i.2.1),i.2.2)
      (.assocInv (simple S a i.1) (simple S b i.2.1) (simple S c i.2.2)) j
  | _, _, .left a, i, j => matchEnd S (b := a) i.2 (.left (simple S a i.2)) j
  | _, _, .leftInv a, i, j =>
    matchEnd S (b := Ends.empty.beside a) ((),i) (.leftInv (simple S a i)) j
  | _, _, .right a, i, j => matchEnd S (b := a) i.1 (.right (simple S a i.1)) j
  | _, _, .rightInv a, i, j =>
    matchEnd S (b := a.beside .empty) (i,()) (.rightInv (simple S a i)) j
  | _, _, .over a b, i, j => matchEnd S (b := b.beside a) (i.2,i.1)
      (.over (simple S a i.1) (simple S b i.2)) j
  | _, _, .under a b, i, j => matchEnd S (b := b.beside a) (i.2,i.1)
      (.under (simple S a i.1) (simple S b i.2)) j
  | _, _, .cup c o, _, j => cups S c o j.1 j.2
  | _, _, .cap c o, i, _ => caps S c o i.1 i.2

end LeanK6.Divisibility.Colors
end
