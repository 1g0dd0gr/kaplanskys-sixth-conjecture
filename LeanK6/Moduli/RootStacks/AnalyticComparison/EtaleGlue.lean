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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtalePieces

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

namespace Atlas.Descent
variable {A : Atlas} [A.Prestack] {ι : Type*} {X : ι → Site} {r : ∀ i, X i ⟶ S}
    (D : A.Descent r)

def support : Sieve S where
  arrows _ q := Nonempty (Piece D q)
  downward_closed h g := h.elim fun x => ⟨x.pull g⟩

theorem covers {R : Sieve S} (hR : R ∈ etaleTopology S) (D : A.Descent (members R)) :
    support D ∈ etaleTopology S := by
  apply etaleTopology.transitive hR
  intro T f hf
  let i := R.arrows.categoryMk f hf
  exact etaleTopology.superset_covering
    (fun _ g hg => ⟨⟨i,g,rfl,hg⟩⟩) (part D i).cover

def choose (q : T ⟶ S) (h : support D q) : Piece D q := Classical.choice h

variable (hd : support D ∈ etaleTopology S)

def glued (hd : support D ∈ etaleTopology S) : Section A S where
  domain := support D
  cover := hd
  obj q h := (choose D q h).obj
  change q h g := (choose D q h).along g (choose D _ ((support D).downward_closed h g))
  self q h := (choose D q h).along_id
  cocycle q h g l := (choose D q h).along_comp g _ l _

def atPiece (q : T ⟶ S) {i : ι} (u : T ⟶ X i) (e : u ≫ r i = q) (g : U ⟶ T)
    (hx : ((part D i).restrict u).domain g) : Piece D (g ≫ q) :=
  ⟨i,g ≫ u,congrArg (g ≫ ·) e,hx⟩

def localMap (q : T ⟶ S) {i : ι} (u : T ⟶ X i) (e : u ≫ r i = q) :
    (part D i).restrict u ⟶ (glued D hd).restrict q where
  app g x z := (atPiece D q u e g x).across (choose D _ z)
  natural g x z b := by
    let a := atPiece D q u e g x
    let c := choose D _ z
    let w := choose D _ ((support D).downward_closed z b)
    change A.map b (a.across c) ≫ c.along b w = a.vertical b ≫ (a.pull b).across w
    rw [Piece.along,← Category.assoc _ (Piece.vertical _ _),Piece.across_natural,
      Category.assoc,Piece.across_comp]

def link (i : ι) : part D i ⟶ (glued D hd).restrict (r i) :=
  localMap D hd (r i) (𝟙 _) rfl

theorem identify (q : T ⟶ S) {i : ι} (u : T ⟶ X i) (e : u ≫ r i = q) :
    localMap D hd q u e =
      (link D hd i).restrict u ≫ eqToHom (congrArg (glued D hd).restrict e) := by
  subst q
  erw [eqToHom_refl,Category.comp_id]
  rfl

theorem agreement (q : T ⟶ S) {i j : ι} (u : T ⟶ X i) (v : T ⟶ X j)
    (e : u ≫ r i = q) (h : v ≫ r j = q) :
    trans D q u v e h ≫ localMap D hd q v h = localMap D hd q u e := by
  apply Section.Hom.ext_cover ((part D j).restrict v).cover
  intro U g x z y
  rw [Section.app_comp _ _ g x y z]
  let a := atPiece D q u e g x
  let b := atPiece D q v h g y
  let c := choose D _ z
  have k : (trans D q u v e h).app g x y = a.across b :=
    congrArg (fun p : (part D i).restrict (g ≫ u) ⟶
      (part D j).restrict (g ≫ v) => p.app (𝟙 U) a.mem b.mem)
      (restrict_trans D q u v e h g)
  exact (congrArg (· ≫ b.across c) k).trans (a.across_comp b c)

theorem link_compatible (q : T ⟶ S) {i j : ι} (u : T ⟶ X i) (v : T ⟶ X j)
    (e : u ≫ r i = q) (h : v ≫ r j = q) :
    (link D hd i).restrict u ≫ trans (canonical r (glued D hd)) q u v e h =
      trans D q u v e h ≫ (link D hd j).restrict v := by
  have k := agreement D hd q u v e h
  rw [identify,identify] at k
  rw [canonical_trans]
  refine Eq.trans ?_ (congrArg (· ≫ eqToHom (congrArg (glued D hd).restrict h.symm)) k.symm |>.trans ?_)
  · rw [Category.assoc,eqToHom_trans]
  rw [Category.assoc,Category.assoc,eqToHom_trans,eqToHom_refl,Category.comp_id]

def isoAt (i : ι) : part D i ≅ (glued D hd).restrict (r i) := asIso (link D hd i)

def iso : D ≅ canonical r (glued D hd) :=
  Pseudofunctor.DescentData.isoMk (isoAt D hd)
    (@fun _ q _ _ u v e h => link_compatible D hd q u v e h)

end Atlas.Descent

end LeanK6.Divisibility.RootComparison.Etale
end
