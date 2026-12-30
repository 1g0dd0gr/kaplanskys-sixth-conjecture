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

public import LeanK6.Moduli.RootStacks.Ratios.Canonical

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 30000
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
variable [Fact (2 ≤ m)] [NeZero r]

def restrictProblem (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (f : T ⟶ S) :
    LineBundleRootData m r S ⥤ LineBundleRootData m r T where
  obj Z := ⟨Z.left.restrict f,Z.right.restrict f,Z.hom.restrict f⟩
  map p :=
    ⟨p.left.restrict f,p.right.restrict f,
      ((Section.pull (atlas m) f).map_comp _ _).symm.trans
        ((congrArg ((Section.pull (atlas m) f).map) p.w).trans
          ((Section.pull (atlas m) f).map_comp _ _))⟩
  map_id _ := CommaMorphism.ext rfl rfl
  map_comp p q := CommaMorphism.ext (p.left.restrict_comp q.left f)
    (p.right.restrict_comp q.right f)

def ordinaryRes (X : Section (roots m r) S) (f : T ⟶ S) :
    ordinary (X.restrict f) ⟶ (ordinary X).restrict f :=
  Ordinary.descend ((Family.eq_iff _ _).mp ((ordinary_value (X.restrict f)).trans
    (congrArg (pull f) (ordinary_value X)).symm))

omit [NeZero r] in
theorem identityScale (x : Local m 1 S) (p : x ⟶ x) (k : Index m) : localScale p k = 1 := by
  rw [Ordinary.local_unique p (𝟙 _)]
  rfl

omit [NeZero r] in
theorem ordinaryRes_scale (X : Section (roots m r) S) (f : T ⟶ S) (g : U ⟶ T)
    (h : X.domain (g ≫ f)) (k : Index m) :
    scalar ((bundle m 1 T).map (ordinaryRes X f)) g h h k = 1 :=
  identityScale (plain (X.obj (g ≫ f) h)) ((ordinaryRes X f).app g h h) k

omit [Fact (2 ≤ m)] in
theorem one_trans {L M N : Bundle m S} (p : L ⟶ M) (q : M ⟶ N) (a : L ⟶ N)
    (hp : ∀ {T : Site} (f : T ⟶ S) (h : L.domain f) (g : M.domain f)
      (k : Index m), scalar p f h g k = 1)
    (hq : ∀ {T : Site} (f : T ⟶ S) (h : M.domain f) (g : N.domain f)
      (k : Index m), scalar q f h g k = 1)
    (ha : ∀ {T : Site} (f : T ⟶ S) (h : L.domain f) (g : N.domain f)
      (k : Index m), scalar a f h g k = 1) :
    p ≫ q = a := by
  apply Section.Hom.ext_cover M.cover
  intro T f h g t
  apply hom_ext
  intro k
  exact (scalar_comp p q f h t g k).trans
    ((congrArg₂ (· * ·) (hp f h t k) (hq f t g k)).trans ((one_mul _).trans (ha f h g k).symm))

def Preserves {L M : Bundle m S} (p : L ⟶ M) : Prop :=
  ∀ {T : Site} (f : T ⟶ S) (h : L.domain f) (g : M.domain f)
    (k : Index m), scalar p f h g k = 1

omit [Fact (2 ≤ m)] in
theorem Preserves.restrict {L M : Bundle m S} {p : L ⟶ M} (e : Preserves p) (f : T ⟶ S) :
    Preserves (p.restrict f) := fun g h a k => e (g ≫ f) h a k

theorem Preserves.identify (X : Section (roots m r) S) : Preserves (identify X) :=
  fun f h _ => scalar_identify X f h

omit [Fact (2 ≤ m)] in
theorem Preserves.square {L M A B : Bundle m S} {a : L ⟶ M} {p : L ⟶ A} {q : M ⟶ B}
    (h : Preserves a) (hp : Preserves p) (hq : Preserves q) (e : A = B) :
    a ≫ q = p ≫ eqToHom e := by
  subst B
  rw [eqToHom_refl,Category.comp_id]
  exact one_trans a q p h hq hp

def IdentityOn {L M : Bundle m S} (p : L ⟶ M) : Prop := ∃ h : L = M, p = eqToHom h

structure PlainIso (W Z : LineBundleRootData m r S) where
  iso : W ≅ Z
  onRight : IdentityOn iso.hom.right

def align {W Z : LineBundleRootData m r S} (a : W.left ⟶ Z.left) (e : W.right = Z.right)
    (h : Preserves ((bundle m 1 S).map a)) (hw : Preserves W.hom) (hz : Preserves Z.hom) :
    PlainIso W Z where
  iso := by
    refine LineBundleRootData.isoOfSquare a (eqToHom e) ?_
    rw [eqToHom_map]
    exact h.square hw hz _
  onRight := ⟨e,rfl⟩

def identifyData (X : Section (roots m r) S) (f : T ⟶ S) :
    PlainIso ((interpret m r T).obj (X.restrict f))
      ((restrictProblem m r f).obj ((interpret m r S).obj X)) :=
  align (ordinaryRes X f) rfl (fun g h _ => ordinaryRes_scale X f g h)
    (Preserves.identify (X.restrict f)) (Preserves.restrict (Preserves.identify X) f)

end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
