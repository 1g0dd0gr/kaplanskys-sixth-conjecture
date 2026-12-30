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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocReadMap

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

variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)] (J : Join t s n a)
  {x : Local t r S} {y : Local s r S} {p : Framed t r S} {q : Framed s r S}

variable {x' : Local t r T} {y' : Local s r T} {p' : Framed t r T} {q' : Framed s r T}


omit [NeZero r] in
theorem viaPair_post {p₁ : Framed t r T} {q₁ : Framed s r T} (f : T ⟶ S)
    (u : p.pull f ⟶ p') (v : q.pull f ⟶ q') (w : p' ⟶ p₁) (z : q' ⟶ q₁) :
    viaPair J f u v ≫ productMap J w z = viaPair J f (u ≫ w) (v ≫ z) := by
  rw [viaPair,viaPair,Category.assoc,product_comp]

omit [NeZero r] in
theorem viaPair_pre {p₁ : Framed t r S} {q₁ : Framed s r S} (f : T ⟶ S)
    (u : p₁ ⟶ p) (v : q₁ ⟶ q) (w : p.pull f ⟶ p') (z : q.pull f ⟶ q') :
    res f (productMap J u v) ≫ viaPair J f w z = viaPair J f (res f u ≫ w) (res f v ≫ z) := by
  refine Framed.hom_ext fun k => ?_
  rw [scale_comp,viaPair_scale,viaPair_scale]
  have e : Framed.scale (res f (productMap J u v)) k =
      (line J k).role.eval (Framed.scale (res f u)) (Framed.scale (res f v)) :=
    Sew.map_push_scale J f.unop.hom u v k
  rw [e, Role.mul]
  rfl

omit [NeZero r] in
theorem viaPair_fork (P : Plan d t) (Q : Plan d s) {b : ∀ i, Framed (d i) r S}
    {c : ∀ i, Framed (d i) r T} (f : T ⟶ S) (u : ∀ i, (b i).pull f ⟶ c i) :
    (Plan.fork J P Q).tileVia f u = viaPair J f (P.tileVia f u) (Q.tileVia f u) := by
  refine Framed.hom_ext fun k => ?_
  rw [tileVia_scale,viaPair_scale,tileVia_scale,tileVia_scale]
  rfl


theorem normalize_change
    (b : Clutching.Normal (productFrame J (Clutching.frame x) (Clutching.frame y)))
    (c : Clutching.Normal (productFrame J (Clutching.frame x') (Clutching.frame y')))
    (f : T ⟶ S) (a : x.pull f ⟶ x') (d : y.pull f ⟶ y')
    (u : Clutching.frame x ⟶ p) (v : Clutching.frame y ⟶ q)
    (u' : Clutching.frame x' ⟶ p') (v' : Clutching.frame y' ⟶ q')
    (w : p.pull f ⟶ p') (z : q.pull f ⟶ q')
    (h : (reset x f ≫ frameHom _ _ a) ≫ u' = res f u ≫ w)
    (k : (reset y f ≫ frameHom _ _ d) ≫ v' = res f v ≫ z) :
    (reset b.obj f ≫ frameHom _ _ (b.transition c f ((rule J r).via (x:=x) (y:=y) f a d))) ≫
      (c.iso ≫ productMap J u' v') =
        res f (b.iso ≫ productMap J u v) ≫ viaPair J f w z := by
  rw [Clutching.Normal.transition_frame,IsIso.hom_inv_id_assoc,viaPair_rule,
    res_comp,Category.assoc,Category.assoc,Category.assoc,IsIso.inv_hom_id_assoc,
    viaPair_post,viaPair_pre,h,k]

end LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
end
