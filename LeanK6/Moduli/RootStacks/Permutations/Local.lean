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

public import LeanK6.Moduli.RootStacks.Permutations.Regularity
public import LeanK6.Moduli.RootStacks.Permutations.Cross

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
open scoped CategoryTheory.Prod Classical
set_option synthInstance.maxSize 7000

universe u v


open Set Topology
namespace Switch
variable {A D B : Presentation} {X Y Z : Space.{u,v}}
    {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
variable (F : PairMap X Y Z)


variable (a : Chart A X) (b : Chart D Y) (c : Chart B Z)
    (R : Cover c.atlas (F.pair a.atlas b.atlas) (A.dim + D.dim))
    (S : Cover c.atlas (F.swap.pair b.atlas a.atlas) (D.dim + A.dim))


local notation "P" => F.present a b c R
local notation "Q" => F.swap.present b a c S

variable {i l : A.Obj × D.Obj} {j m : D.Obj × A.Obj} {x y : A.Obj} {d e : D.Obj}

theorem section_eq (h : (x,d) ∈ (P).U i) (k : (d,x) ∈ (Q).U j) :
    rev (R.p.app ((P).sectionAt i ⟨_,h⟩)) = S.p.app ((Q).sectionAt j ⟨_,k⟩) :=
  relates ((P).section_eq h).symm ((Q).section_eq k).symm

def arrow (h : (x,d) ∈ (P).U i) (k : (d,x) ∈ (Q).U j) :
    (P).obj i ⟨_,h⟩ ⟶ (Q).obj j ⟨_,k⟩ :=
  B.arrow (c.encode (comparison F a b c R S _ _ (section_eq F a b c R S h k))) (c.s _) (c.t _)

theorem natural (h : (x,d) ∈ (P).U i) (k : (y,e) ∈ (P).U l)
    (r : (d,x) ∈ (Q).U j) (s : (e,y) ∈ (Q).U m) (u : x ⟶ y) (v : d ⟶ e) :
    (P).arrow h k (u ×ₘ v) ≫ arrow F a b c R S k s =
      arrow F a b c R S h r ≫ (Q).arrow r s (v ×ₘ u) := by
  apply Subtype.ext
  have a₁ := (P).start h (u ×ₘ v)
  have a₂ := (P).stop k (u ×ₘ v)
  have b₁ := (Q).start r (v ×ₘ u)
  have b₂ := (Q).stop s (v ×ₘ u)
  have u₁ := (B.raw_t ((P).arrow h k (u ×ₘ v))).trans (B.raw_s (arrow F a b c R S k s)).symm
  have u₂ := (B.raw_t (arrow F a b c R S h r)).trans (B.raw_s ((Q).arrow r s (v ×ₘ u))).symm
  exact c.encode_square (p:=u₁) (q:=u₂) (compare_arrows F a b c R S
    ((P).sectionAt i ⟨_,h⟩) ((P).sectionAt l ⟨_,k⟩) ((Q).sectionAt j ⟨_,r⟩) ((Q).sectionAt m ⟨_,s⟩)
    (A.raw u) (D.raw v) a₁ a₂ b₁ b₂)
    (F.present_arrow a b c R ⟨_,_,_,_,a₁,a₂⟩) rfl rfl
    (F.swap.present_arrow b a c S ⟨_,_,_,_,b₁,b₂⟩)

theorem continuous {T : Type} [TopologicalSpace T] {x : T → A.Obj} {d : T → D.Obj}
    (hx : Continuous x) (hd : Continuous d) (h : ∀ t, (x t,d t) ∈ (P).U i) (k : ∀ t, (d t,x t) ∈ (Q).U j) :
    Continuous (fun t => (⟨_,_,arrow F a b c R S (h t) (k t)⟩ : Orbifold.Arrow B.Obj)) := by
  have hp : Continuous (fun t => (⟨(x t,d t),h t⟩ : (P).U i)) := (hx.prodMk hd).subtype_mk _
  have hq : Continuous (fun t => (⟨(d t,x t),k t⟩ : (Q).U j)) := (hd.prodMk hx).subtype_mk _
  apply (B.continuous_arrows _).mpr
  have hz (t) : (exchange R.p).regular.map ((P).sectionAt i ⟨_,h t⟩) =
      S.p.map ((Q).sectionAt j ⟨_,k t⟩) :=
    ((exchange R.p).regular_app _).trans (section_eq F a b c R S (h t) (k t))
  exact ((change F a b c R S).regular.continuous.comp (Affine.continuous_glue
    (((P).sectionAt i).continuous.comp hp) (((Q).sectionAt j).continuous.comp hq) hz)).congr
      (fun t => regular_app F a b c R S _ _ (section_eq F a b c R S (h t) (k t)))

def cross : Cross (P).localMap (Q).localMap where
  app := arrow F a b c R S
  natural := natural F a b c R S
  continuous h k _ _ := continuous F a b c R S h k

def localCompare (kA : ClosedHermitianForm A) (kD : ClosedHermitianForm D) :
    (P).family kA kD ⟶ ((Q).family kD kA).flip :=
  (cross F a b c R S).compare kA.normal kD.normal

end Switch

end LeanK6.Divisibility.Algebraic.Fibered
end
