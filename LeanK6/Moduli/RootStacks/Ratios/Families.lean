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

public import LeanK6.Moduli.RootStacks.Ratios.Cover

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter


open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}


structure Family (m : ℕ) (S : Site) where
  domain : Sieve S
  cover : domain ∈ etaleTopology S
  data : ∀ {T : Site} (f : T ⟶ S), domain f → Data m T.unop
  change : ∀ {T U : Site} (f : T ⟶ S) (hf : domain f) (g : U ⟶ T),
    ((data f hf).push g.unop.hom.toRingHom).Rel
      (data (g ≫ f) (domain.downward_closed hf g))

namespace Family

def single (d : Data m S.unop) : Family m S where
  domain := ⊤
  cover := etaleTopology.top_mem S
  data f _ := d.push f.unop.hom.toRingHom
  change _ _ _ := .refl _

def restrict (X : Family m S) (f : T ⟶ S) : Family m T where
  domain := X.domain.pullback f
  cover := etaleTopology.pullback_stable f X.cover
  data g h := X.data (g ≫ f) h
  change g h k := X.change (g ≫ f) h k

def Rel (X Y : Family m S) : Prop :=
  ∀ {T : Site} (f : T ⟶ S) (h : X.domain f) (g : Y.domain f),
    (X.data f h).Rel (Y.data f g)

variable {X Y Z : Family m S}

@[refl] theorem Rel.refl (X : Family m S) : X.Rel X := fun _ _ _ => .refl _

@[symm] theorem Rel.symm (h : X.Rel Y) : Y.Rel X := fun f g l => (h f l g).symm

theorem Rel.trans (h : X.Rel Y) (l : Y.Rel Z) : X.Rel Z := by
  intro T f hx hz
  apply Data.from_cover (etaleTopology.pullback_stable f Y.cover)
  intro U g hg
  exact (X.change f hx g).trans ((h _ _ hg).trans
    ((l _ hg _).trans (Z.change f hz g).symm))

theorem Rel.restrict (h : X.Rel Y) (f : T ⟶ S) : (X.restrict f).Rel (Y.restrict f) :=
  fun g hx hy => h (g ≫ f) hx hy

theorem Rel.of_cover {P : Sieve S} (p : P ∈ etaleTopology S)
    (h : ∀ {T : Site} (f : T ⟶ S), P f → (X.restrict f).Rel (Y.restrict f)) : X.Rel Y := by
  intro T f hx hy
  apply Data.from_cover (etaleTopology.pullback_stable f p)
  intro U g hg
  exact (X.change f hx g).trans ((h (g ≫ f) hg (𝟙 U)
    (X.domain.downward_closed hx g) (Y.domain.downward_closed hy g)).trans (Y.change f hy g).symm)

def classes (m : ℕ) (S : Site) : Setoid (Family m S) where
  r := Rel
  iseqv := ⟨Rel.refl,Rel.symm,Rel.trans⟩

def adapted (X : Family m S) : Sieve S where
  arrows := fun {_} f => ∃ h : X.domain f, ∃ a : TreeIndex m, (X.data f h).Fits (tree a)
  downward_closed := by
    rintro T U f ⟨hf,a,h⟩ g
    exact ⟨_,a,(h.push g.unop.hom.toRingHom).transfer (X.change f hf g)⟩

theorem adapted_cover (X : Family m S) : X.adapted ∈ etaleTopology S := by
  apply etaleTopology.transitive X.cover
  intro T f hf
  refine etaleTopology.superset_covering ?_ (Data.covering (S:=T) (X.data f hf))
  rintro U g ⟨a,h⟩
  exact ⟨_,a,h.transfer (X.change f hf g)⟩

end Family

abbrev CrossRatios (m : ℕ) (S : Site) := Quotient (Family.classes m S)

def Family.value (X : Family m S) : CrossRatios m S := Quotient.mk _ X

theorem Family.eq_iff (X Y : Family m S) : X.value = Y.value ↔ X.Rel Y :=
  Quotient.eq

def pull (f : T ⟶ S) : CrossRatios m S → CrossRatios m T :=
  Quotient.map (fun X => X.restrict f) (fun _ _ h => Family.Rel.restrict h f)

theorem pull_value (X : Family m S) (f : T ⟶ S) :
    pull f X.value = (X.restrict f).value := rfl

theorem pull_id (x : CrossRatios m S) : pull (𝟙 S) x = x :=
  Quotient.inductionOn x fun _ => rfl

theorem pull_comp (f : T ⟶ S) (g : U ⟶ T) (x : CrossRatios m S) :
    pull g (pull f x) = pull (g ≫ f) x :=
  Quotient.inductionOn x fun _ => rfl

theorem separated {P : Sieve S} (h : P ∈ etaleTopology S) (x y : CrossRatios m S)
    (e : ∀ {T : Site} (f : T ⟶ S), P f → pull f x = pull f y) : x = y := by
  induction x using Quotient.inductionOn with | _ X =>
  induction y using Quotient.inductionOn with | _ Y =>
  apply (Family.eq_iff X Y).mpr
  exact Family.Rel.of_cover h fun f hf => (Family.eq_iff _ _).mp (e f hf)

end LeanK6.Divisibility.RootAlgebra.Ratios
end
