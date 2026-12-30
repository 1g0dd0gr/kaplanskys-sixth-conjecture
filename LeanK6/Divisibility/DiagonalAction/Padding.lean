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
public import LeanK6.Divisibility.ProductCategories.Norms

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.ProductComparison
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.TraceBounds LeanK6.TraceBounds.Center LeanK6.TraceBounds.Plank
open LeanK6.TraceBounds.External LeanK6.TraceBounds.Stage
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500

variable {p : ℕ} [Fact p.Prime] {H E : Type}
  [Ring H] [HopfAlgebra (Local p) H] [Ring E] [HopfAlgebra (Local p) E]
local notation "K" => Local p

section Product
variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  {b : Basis ι (Local p) H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {N : ℕ} {Q : Central b hb N}
  {be : Basis (ι × ι) (Local p) E} {hbe : Fits be (times t t)}
  {he : read be = grid (read b) (cop (read b))}
  {M : Forgotten be hbe}
  {A : ∀ U : Letter.{0} (times t t) (read be), Cover hb hs he U}


namespace Padding

def slots : Spelling K → ℕ
  | .tensor u v => slots u + slots v
  | .dual u => slots u
  | _ => 1

def left (X : Tile b hb) : Tile b hb :=
  ⟨_,X.R,X.l.tensor .unit,X.r⟩

def right (X : Tile b hb) : Tile b hb :=
  ⟨X.L,_,X.l,Form.tensor .unit X.r⟩

inductive Pads (X : Tile b hb) : Tile b hb → Prop
  | refl : Pads X X
  | addLeft {Y} (e : Pads X Y) : Pads X (left Y)
  | addRight {Y} (e : Pads X Y) : Pads X (right Y)

theorem extend (X : Tile b hb) (m n : ℕ) :
    ∃ Y, Pads X Y ∧ slots Y.l.spelling = slots X.l.spelling + m ∧
      slots Y.r.spelling = slots X.r.spelling + n := by
  induction n with
  | zero =>
    induction m with
    | zero => exact ⟨X,.refl,rfl,rfl⟩
    | succ m ih =>
      obtain ⟨Y,e,h,g⟩ := ih
      refine ⟨left Y,e.addLeft,?_,g⟩
      change slots Y.l.spelling + 1 = _
      rw [h,Nat.add_assoc]
  | succ n ih =>
    obtain ⟨Y,e,h,g⟩ := ih
    refine ⟨right Y,e.addRight,h,?_⟩
    change 1 + slots Y.r.spelling = _
    rw [g,Nat.add_comm 1,Nat.add_assoc]

def Balanced (Y : Tile b hb) := slots Y.l.spelling = slots Y.r.spelling

theorem balance (X : Tile b hb) : ∃ Y, Pads X Y ∧ Balanced Y := by
  let m := slots X.l.spelling
  let n := slots X.r.spelling
  obtain ⟨Y,e,h,g⟩ := extend X (n-m) (m-n)
  refine ⟨Y,e,?_⟩
  unfold Balanced
  rw [h,g]
  change m + (n-m) = n + (m-n)
  omega

variable {U V W Z : Letter.{0} t (read b)}
  {u : Form b hb U} {v : Form b hb V} {w : Form b hb W} {z : Form b hb Z}

structure Iso (Q : Central b hb N) (u : Form b hb U) (v : Form b hb V) where
  f : Maps U V
  g : Maps V U
  hf : 0 ≤ Q.r u v f
  hg : 0 ≤ Q.r v u g
  gf : g.val * f.val = 1
  fg : f.val * g.val = 1

def Iso.symm (e : Iso Q u v) : Iso Q v u :=
  ⟨e.g,e.f,e.hg,e.hf,e.fg,e.gf⟩

def Iso.refl (R : Q.Ribbon hs) (u : Form b hb U) : Iso Q u u :=
  ⟨⟨1,(R.ident u).choose⟩,⟨1,(R.ident u).choose⟩,(R.ident u).choose_spec,
    (R.ident u).choose_spec,Matrix.one_mul _,Matrix.one_mul _⟩

def Iso.trans (e : Iso Q u v) (k : Iso Q v w) : Iso Q u w :=
  ⟨⟨_, Maps.comp k.f.property e.f.property⟩,⟨_,Maps.comp e.g.property k.g.property⟩,
    (add_nonneg k.hf e.hf).trans (Q.comp _ _ _ _ _),
    (add_nonneg e.hg k.hg).trans (Q.comp _ _ _ _ _),by
      change e.g.val * k.g.val * (k.f.val * e.f.val) = 1
      rw [Matrix.mul_assoc,← Matrix.mul_assoc k.g.val,k.gf,Matrix.one_mul,e.gf],by
      change k.f.val * e.f.val * (e.g.val * k.g.val) = 1
      rw [Matrix.mul_assoc,← Matrix.mul_assoc e.f.val,e.fg,Matrix.one_mul,k.fg]⟩

def Iso.ofPerm (e : U.V ≃ V.V) (a : Q.Support u v (perm K e)) (c : Q.Support v u (perm K e.symm)) :
    Iso Q u v :=
  ⟨⟨_,a.choose⟩,⟨_,c.choose⟩,a.choose_spec,c.choose_spec,External.perm_inverse K e,
    External.perm_cancel K e⟩

def Iso.lift (e : Iso Q u v) (k : Iso Q w z) (a : Maps U W) : Maps V Z :=
  ⟨_,Maps.comp k.f.property (Maps.comp a.property e.g.property)⟩

theorem Iso.lower (e : Iso Q u v) (k : Iso Q w z) (a : Maps U W) :
    Q.r u w a ≤ Q.r v z (e.lift k a) :=
  (le_add_of_nonneg_left k.hf).trans ((add_le_add le_rfl ((le_add_of_nonneg_right e.hg).trans
    (Q.comp _ _ _ a e.g))).trans (Q.comp _ _ _ k.f _))

theorem Iso.value (e : Iso Q u v) (k : Iso Q w z) (a : Maps U W) :
    Q.r v z (e.lift k a) = Q.r u w a := by
  apply le_antisymm _ (e.lower k a)
  have h : e.symm.lift k.symm (e.lift k a) = a := by
    apply Subtype.ext
    change k.g.val * (k.f.val * (a.val * e.g.val) * e.f.val) = a.val
    rw [Matrix.mul_assoc,← Matrix.mul_assoc k.g.val,k.gf,Matrix.one_mul,
      Matrix.mul_assoc,e.gf,Matrix.mul_one]
  exact (e.symm.lower k.symm (e.lift k a)).trans_eq (congrArg (Q.r u w) h)

variable {X Y X' Y' : Tile b hb}

structure Transport (Q : Central b hb N) (X Y : Tile b hb) where
  l : Iso Q X.l Y.l
  r : Iso Q X.r Y.r

theorem Pads.transport (R : Q.Ribbon hs) (p : Pads X Y) : Nonempty (Transport Q X Y) := by
  induction p with
  | refl => exact ⟨⟨Iso.refl R X.l,Iso.refl R X.r⟩⟩
  | @addLeft Y _ ih =>
    obtain ⟨e⟩ := ih
    exact ⟨⟨e.l.trans (Iso.ofPerm _ (R.runit Y.l).1 (R.runit Y.l).2).symm,e.r⟩⟩
  | @addRight Y _ ih =>
    obtain ⟨e⟩ := ih
    exact ⟨⟨e.l,e.r.trans (Iso.ofPerm _ (R.lunit Y.r).1 (R.lunit Y.r).2).symm⟩⟩

namespace Transport

def symm (e : Transport Q X Y) : Transport Q Y X := ⟨e.l.symm,e.r.symm⟩

def mat (e : Transport Q X Y) : Matrix Y.V X.V K := e.l.f.val ⊗ₖ e.r.f.val

theorem cancel (e : Transport Q X Y) : e.symm.mat * e.mat = 1 := by
  change (e.l.g.val ⊗ₖ e.r.g.val) * (e.l.f.val ⊗ₖ e.r.f.val) = _
  rw [← Matrix.mul_kronecker_mul,e.l.gf,e.r.gf,Matrix.one_kronecker_one]

theorem reverse (e : Transport Q X Y) : e.mat * e.symm.mat = 1 := e.symm.cancel

theorem admits (e : Transport Q X Y) : Admits Q X Y 0 e.mat :=
  Admits.basis e.l.f e.r.f (add_nonneg e.l.hf e.r.hf)

def move (e : Transport Q X X') (k : Transport Q Y Y') (a : Matrix Y.V X.V K) :
    Matrix Y'.V X'.V K := k.mat * (a * e.symm.mat)

theorem pure (e : Transport Q X X') (k : Transport Q Y Y') (a : Maps X.L Y.L) (c : Maps X.R Y.R) :
    e.move k (a.val ⊗ₖ c.val) = (e.l.lift k.l a).val ⊗ₖ (e.r.lift k.r c).val := by
  rw [move,mat,mat,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  rfl

theorem undo (e : Transport Q X X') (k : Transport Q Y Y') (a : Matrix Y.V X.V K) :
    e.symm.move k.symm (e.move k a) = a := by
  change k.symm.mat * (k.mat * (a * e.symm.mat) * e.mat) = a
  rw [Matrix.mul_assoc,← Matrix.mul_assoc k.symm.mat,k.cancel,Matrix.one_mul,
    Matrix.mul_assoc,e.cancel,Matrix.mul_one]

theorem lower (e : Transport Q X X') (k : Transport Q Y Y') (a : Matrix Y.V X.V K)
    {v : WithTop ℝ} (h : Admits Q X Y v a) : Admits Q X' Y' v (e.move k a) := by
  have g := k.admits.comp (h.comp e.symm.admits)
  rwa [add_zero,zero_add] at g

theorem fee (e : Transport Q X X') (k : Transport Q Y Y')
    (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    {y : Slot (ι × ι) → K} (he : y = grid (read b) (cop (read b)))
    (a : Maps (X.out hs he) (Y.out hs he)) :
    ∃ f : Maps (X'.out hs he) (Y'.out hs he), f.val = e.move k a.val ∧
      Tile.fee Q X' Y' f = Tile.fee Q X Y a := by
  obtain ⟨f,hf,h⟩ := (e.lower k a.val (Admits.of_fee a le_rfl)).gives_fee (hs:=hs) (he:=he)
  refine ⟨f,hf,le_antisymm ?_ h⟩
  obtain ⟨g,hg,gf⟩ := (e.symm.lower k.symm f.val (Admits.of_fee f le_rfl)).gives_fee (hs:=hs) (he:=he)
  rw [hf,e.undo] at hg
  have hga : g = a := Subtype.ext hg
  rwa [hga] at gf

theorem integral (price : Formula Q hs he M) (e : Transport Q X Y) :
    M.Support (Tile.display be hbe hs he X) (Tile.display be hbe hs he Y) e.mat := by
  obtain ⟨h,k⟩ := price.1 X Y e.l.f e.r.f
  exact ⟨h,(add_nonneg e.l.hf e.r.hf).trans k⟩

theorem gauge_lower (price : Formula Q hs he M) (e : Transport Q X X') (k : Transport Q Y Y')
    (a : arrows (X.out hs he).R (Y.out hs he).R) :
    ∃ h : e.move k a.val ∈ arrows (X'.out hs he).R (Y'.out hs he).R,
      M.gauge (Tile.display be hbe hs he X) (Tile.display be hbe hs he Y) a ≤
        M.gauge (Tile.display be hbe hs he X') (Tile.display be hbe hs he Y')
          ⟨e.move k a.val,h⟩ := by
  have m := e.symm.integral price
  have n := k.integral price
  exact ⟨arrows.comp n.choose (arrows.comp a.property m.choose),
    (le_add_of_nonneg_left n.choose_spec).trans ((add_le_add le_rfl
      ((le_add_of_nonneg_right m.choose_spec).trans (M.comp _ _ _ a ⟨_,m.choose⟩))).trans
        (M.comp _ _ _ ⟨_,n.choose⟩ _))⟩

theorem gauge (price : Formula Q hs he M) (e : Transport Q X X') (k : Transport Q Y Y')
    (a : arrows (X.out hs he).R (Y.out hs he).R) :
    ∃ f : arrows (X'.out hs he).R (Y'.out hs he).R, f.val = e.move k a.val ∧
      M.gauge (Tile.display be hbe hs he X') (Tile.display be hbe hs he Y') f =
        M.gauge (Tile.display be hbe hs he X) (Tile.display be hbe hs he Y) a := by
  obtain ⟨h,hf⟩ := e.gauge_lower price k a
  let f : arrows (X'.out hs he).R (Y'.out hs he).R := ⟨e.move k a.val,h⟩
  refine ⟨f,rfl,le_antisymm ?_ hf⟩
  obtain ⟨g,hg⟩ := e.symm.gauge_lower price k.symm f
  have eq : (⟨e.symm.move k.symm f.val,g⟩ : arrows (X.out hs he).R (Y.out hs he).R) = a :=
    Subtype.ext (e.undo k a.val)
  rwa [eq] at hg

end Transport

theorem padded_bound (price : Formula Q hs he M)
    (e : Transport Q X X') (k : Transport Q Y Y') (a : Maps X.L Y.L) (c : Maps X.R Y.R) :
    ∃ h : a.val ⊗ₖ c.val ∈ arrows (X.out hs he).R (Y.out hs he).R,
    ∃ f : arrows (X'.out hs he).R (Y'.out hs he).R,
      f.val = e.move k (a.val ⊗ₖ c.val) ∧
      Q.r X.l Y.l a + Q.r X.r Y.r c ≤
        M.gauge (Tile.display be hbe hs he X') (Tile.display be hbe hs he Y') f ∧
      M.gauge (Tile.display be hbe hs he X') (Tile.display be hbe hs he Y') f =
        M.gauge (Tile.display be hbe hs he X) (Tile.display be hbe hs he Y) ⟨_,h⟩ := by
  have h : a.val ⊗ₖ c.val ∈ arrows (X.out hs he).R (Y.out hs he).R := by
    let f := separate b hb hs he X.L X.R Y.L Y.R (a ⊗ₜ[K] c)
    rw [← separate_tmul b hb hs he X.L X.R Y.L Y.R a c]
    exact f.property.1
  obtain ⟨f,hf,g⟩ := e.gauge price k ⟨_,h⟩
  refine ⟨h,f,hf,?_,g⟩
  obtain ⟨u,hu⟩ := price.1 X' Y' (e.l.lift k.l a) (e.r.lift k.r c)
  rw [e.l.value,e.r.value] at hu
  have heq : f = ⟨(e.l.lift k.l a).val ⊗ₖ (e.r.lift k.r c).val,u⟩ :=
    Subtype.ext (hf.trans (e.pure k a c))
  rwa [heq]

theorem rectangular (price : Formula Q hs he M) (R : Q.Ribbon hs)
    (X Y : Tile b hb) (a : Maps X.L Y.L) (c : Maps X.R Y.R) :
    ∃ X' Y', Pads X X' ∧ Pads Y Y' ∧ Balanced X' ∧ Balanced Y' ∧
      ∃ e : Transport Q X X', ∃ k : Transport Q Y Y',
      ∃ h : a.val ⊗ₖ c.val ∈ arrows (X.out hs he).R (Y.out hs he).R,
      ∃ f : arrows (X'.out hs he).R (Y'.out hs he).R,
        f.val = e.move k (a.val ⊗ₖ c.val) ∧
        Q.r X.l Y.l a + Q.r X.r Y.r c ≤
          M.gauge (Tile.display be hbe hs he X') (Tile.display be hbe hs he Y') f ∧
        M.gauge (Tile.display be hbe hs he X') (Tile.display be hbe hs he Y') f =
          M.gauge (Tile.display be hbe hs he X) (Tile.display be hbe hs he Y) ⟨_,h⟩ := by
  obtain ⟨X',p,h⟩ := balance X
  obtain ⟨Y',q,g⟩ := balance Y
  obtain ⟨e⟩ := p.transport R
  obtain ⟨k⟩ := q.transport R
  exact ⟨X',Y',p,q,h,g,e,k,padded_bound price e k a c⟩

end Padding
end Product
end LeanK6.Divisibility.ProductComparison
end
