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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocChange

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 71000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical CategoryTheory.Prod
open Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open RootComparison.Etale.Clutching.Framed RootComparison.Etale.Gerbe
open LeanK6.PeriodMaps.Spheres
variable {S T U V : Site}
variable {m t s n a r : ℕ} [NeZero r]
variable {ι : Type} {d : ι → ℕ} [∀ i, Fact (2 ≤ d i)] {P Q : Plan d n}

variable [hn : Fact (2 ≤ n)] {X : ∀ i, On (d i) r S} {Y : ∀ i, On (d i) r T}

def valuesChange (X : ∀ i, On (d i) r S) (f : T ⟶ S) (h : meet X f)
    (g : U ⟶ T) (i : ι) : (values X f h i).pull g ⟶
      values X (g ≫ f) ((meet X).downward_closed h g) i :=
  reset ((X i).obj f (h i)) g ≫ frameHom _ _ ((X i).change f (h i) g)

theorem readChange (P : Plan d n) (X : ∀ i, On (d i) r S) (f : T ⟶ S) (h : meet X f)
    (g : U ⟶ T) (b : (P.stack X).domain f) :
    (reset ((P.stack X).obj f b) g ≫ frameHom _ _ ((P.stack X).change f b g)) ≫
      P.interpret X (g ≫ f) ((meet X).downward_closed h g) ((P.stack X).domain.downward_closed b g) =
      res g (P.interpret X f h b) ≫ P.tileVia g (valuesChange X f h g) := by
  revert hn
  induction P with
  | leaf i =>
    intro _ b
    have e : (Plan.leaf (d:=d) i).tileVia g (valuesChange X f h g) = valuesChange X f h g i := by
      refine Framed.hom_ext fun k => ?_
      rw [tileVia_scale]
      rfl
    rw [e]
    exact (Category.comp_id (valuesChange X f h g i)).trans
      ((Category.id_comp _).symm.trans
        (congrArg (· ≫ valuesChange X f h g i) (res_id g (values X f h i)).symm))
  | @fork t s n a ht hs hn J p q hp hq =>
    intro _ b
    rw [viaPair_fork]
    let c := ((rule J r).domain (p.stack X) (q.stack X)).downward_closed b g
    let v := (rule J r).selected (p.stack X) (q.stack X) f b
    let w := (rule J r).selected (p.stack X) (q.stack X) (g ≫ f) c
    let p₁ := (rule J r).left (p.stack X) (q.stack X) f b
    let q₁ := (rule J r).right (p.stack X) (q.stack X) f b
    let p₂ := (rule J r).left (p.stack X) (q.stack X) (g ≫ f) c
    let q₂ := (rule J r).right (p.stack X) (q.stack X) (g ≫ f) c
    let k := (meet X).downward_closed h g
    exact normalize_change J v w g ((p.stack X).change f p₁ g) ((q.stack X).change f q₁ g)
      (p.interpret X _ h p₁) (q.interpret X _ h q₁) (p.interpret X _ k p₂) (q.interpret X _ k q₂)
      (p.tileVia g (valuesChange X f h g)) (q.tileVia g (valuesChange X f h g)) (hp p₁) (hq q₁)

theorem reading_change (P : Plan d n) (X : ∀ i, On (d i) r S) (f : T ⟶ S) (h : meet X f)
    (g : U ⟶ T) (b : (P.stack X).domain f) :
    (P.stack X).change f b g = (P.reading X f h b).transition
      (P.reading X (g ≫ f) ((meet X).downward_closed h g) ((P.stack X).domain.downward_closed b g)) g
        (P.tileVia g (valuesChange X f h g)) := by
  apply (frameHom _ _).injective
  refine Eq.trans ?_ ((P.reading X f h b).transition_frame
    (P.reading X (g ≫ f) ((meet X).downward_closed h g) ((P.stack X).domain.downward_closed b g))
      g (P.tileVia g (valuesChange X f h g))).symm
  dsimp only [reading]
  apply (cancel_epi (reset ((P.stack X).obj f b) g)).mp
  apply (cancel_mono (P.interpret X (g ≫ f) ((meet X).downward_closed h g)
    ((P.stack X).domain.downward_closed b g))).mp
  rw [IsIso.hom_inv_id_assoc,P.readChange X f h g b]
  simp only [Category.assoc,IsIso.inv_hom_id,Category.comp_id]

end LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
end
