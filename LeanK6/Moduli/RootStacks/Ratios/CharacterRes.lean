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

public import LeanK6.Moduli.RootStacks.Ratios.Character
public import LeanK6.Moduli.RootStacks.Ratios.ResMorphism

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 22000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}


namespace Line

theorem global_pull {L : Bundle m S} (p : L ⟶ L) (k : Index m) (f : T ⟶ S) :
    Units.map f.unop.hom.toMonoidHom (globalScalar p k) = globalScalar (p.restrict f) k := by
  apply Units.ext
  apply Frame.Transport.unique_scalar (L.restrict f).cover
  intro U g h
  exact congrArg Units.val ((global_res p k (g ≫ f) h).trans (global_res (p.restrict f) k g h).symm)

theorem global_natural {L M : Bundle m S} (p : L ⟶ L) (q : M ⟶ M) (u : L ⟶ M)
    (e : p ≫ u = u ≫ q) (k : Index m) : globalScalar p k = globalScalar q k := by
  apply Units.ext
  apply Frame.Transport.unique_scalar (etaleTopology.intersection_covering L.cover M.cover)
  intro T f h
  have g : scalar p f h.1 h.1 k * scalar u f h.1 h.2 k =
      scalar u f h.1 h.2 k * scalar q f h.2 h.2 k := by
    rw [← scalar_comp,← scalar_comp,e]
  rw [mul_comm (scalar u _ _ _ _)] at g
  exact congrArg Units.val ((global_res p k f h.1).trans
    ((mul_right_cancel g).trans (global_res q k f h.2).symm))

variable [Fact (2 ≤ m)] [NeZero r]

theorem character_natural {L M : Roots m r S} (p : L ⟶ L) (q : M ⟶ M) (u : L ⟶ M)
    (e : p ≫ u = u ≫ q) (k : Index m) : character p k = character q k :=
  Subtype.ext (global_natural p.right q.right u.right (congrArg CommaMorphism.right e) k)

theorem character_pull {L : Roots m r S} (p : L ⟶ L) (k : Index m) (f : T ⟶ S) :
    Units.map f.unop.hom.toMonoidHom (character p k).val =
      (character ((restrictRoots m r f).map p) k).val :=
  global_pull p.right k f

theorem character_square {A B : Type 1} [Category.{1} A] [Category.{1} B]
    {F : A ⥤ Roots m r S} {G : B ⥤ Roots m r T} {P : A ⥤ B} {f : T ⟶ S}
    (e : P ⋙ G ≅ F ⋙ restrictRoots m r f) {X : A} (p : X ⟶ X) (k : Index m) :
    Units.map f.unop.hom.toMonoidHom (character (F.map p) k).val =
      (character (G.map (P.map p)) k).val :=
  (character_pull (F.map p) k f).trans (congrArg Subtype.val
    (character_natural (G.map (P.map p)) ((restrictRoots m r f).map (F.map p))
      (e.hom.app X) (e.hom.naturality p) k).symm)

abbrev classifyAt (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (S : Site) :
    Section (roots m r) S ⥤ Roots m r S :=
  ((classifyMorphism m r).app (.mk (op S))).toFunctor

def naturalAt (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (f : T ⟶ S) :
    Section.pull (roots m r) f ⋙ classifyAt m r T ≅ classifyAt m r S ⋙ restrictRoots m r f :=
  Cat.Hom.toNatIso ((classifyMorphism m r).naturality f.op.toLoc)

end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
