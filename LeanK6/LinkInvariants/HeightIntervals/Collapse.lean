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

public import LeanK6.LinkInvariants.HeightIntervals.Shear

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

namespace LeanK6.Divisibility.Slabs
open LinkPosition Set Filter Topology
open scoped Classical
variable {V : Type*} {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ}
    {i j k v : V} {a b c t u h : ℝ}

open LeanK6.Statements.Links LinkApprox Spatial Framing FramingMotion
variable {C : Type*} {n : ℕ} [NeZero n]
variable {B B' W W' U F : C → Fin n → E3}
    {i j k l : Vertex C n} {D : Type} {col : C → D}

variable [Finite C] {p : MeshState C n}

omit [Finite C] in
theorem single_flat (h : SingleTie (yCoord p.1) i (cycle C n i)) (hn : 3 ≤ n) :
    ∀ j, above p j = 0 → j = i := by
  intro j e
  obtain ⟨_,_,t⟩ := h
  rcases t _ _ ((cycle_noShort C hn).step j) (sub_eq_zero.mp e).symm with a|⟨g,k⟩
  · exact a.1.symm
  exact ((cycle_noShort C hn).twice j ((k.symm.trans (congrArg _ g)))).elim

omit [Finite C] [NeZero n] in
theorem shear_height (p : MeshState C n) (k l : Fin 3) (hk : 1 ≠ k) (t : ℝ) :
    yCoord (applyLinear (shear k l t) p).1 = yCoord p.1 := by
  funext i
  exact shear_other _ _ _ hk _ _

omit [Finite C] in
theorem horizontal_edge (a : Admissible p)
    (h : SingleTie (yCoord p.1) i (cycle C n i))
    (e : zCoord p.1 i = zCoord p.1 (cycle C n i)) :
    xCoord p.1 i ≠ xCoord p.1 (cycle C n i) := by
  intro u
  obtain ⟨c,k⟩ := i
  apply polygonFin_edge_ne a.embedded c k
  ext j
  fin_cases j
  · exact u.symm
  · exact h.2.1.symm
  exact e.symm

def Collapsed (p : MeshState C n) (i : Vertex C n) :=
  xCoord p.1 i = xCoord p.1 (cycle C n i)

theorem wall_of_collapsed
    (h : ∀ p : MeshState C n, Admissible p → ∀ i, SingleTie (yCoord p.1) i (cycle C n i) →
      Collapsed p i → Determined p col) :
    WallCondition C n col := by
  intro p a i g
  have zcase (q : MeshState C n) (b : Admissible q) (e : yCoord q.1 = yCoord p.1)
      (neq : zCoord q.1 i ≠ zCoord q.1 (cycle C n i)) : Determined q col := by
    let t := (xCoord q.1 (cycle C n i) - xCoord q.1 i) / (zCoord q.1 i - zCoord q.1 (cycle C n i))
    apply shear_decision (u:=0) (v:=2) b (by decide) (by decide) t
    apply h _ (linear_admissible b _ (shear_inj _ _ (by decide) _)) i
    · rw [shear_height _ _ _ (by decide), e]
      exact g
    have eq (j : Vertex C n) : xCoord (applyLinear (shear 0 2 t) q).1 j =
        xCoord q.1 j + t * zCoord q.1 j := shear_self ..
    rw [Collapsed,eq,eq]
    have ht := div_mul_cancel₀ (xCoord q.1 (cycle C n i) - xCoord q.1 i) (sub_ne_zero.mpr neq)
    unfold t
    linarith
  by_cases e : zCoord p.1 i = zCoord p.1 (cycle C n i)
  · apply shear_decision (u:=2) (v:=0) a (by decide) (by decide) 1
    apply zcase _ (linear_admissible a _ (shear_inj _ _ (by decide) _)) (shear_height _ _ _ (by decide) _)
    have eq (j : Vertex C n) : zCoord (applyLinear (shear 2 0 1) p).1 j =
        zCoord p.1 j + 1 * xCoord p.1 j := shear_self ..
    rw [eq,eq,e,one_mul,one_mul]
    exact fun u => horizontal_edge a g e (add_left_cancel u)
  exact zcase p a rfl e

end LeanK6.Divisibility.Slabs
end

