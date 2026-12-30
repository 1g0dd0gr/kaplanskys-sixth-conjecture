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

public import LeanK6.ColoredSpheres.Cabling.Quad
public import LeanK6.ColoredSpheres.Cabling.Rigid
public import LeanK6.ColoredSpheres.Cabling.Product
public import LeanK6.ColoredSpheres.Cabling.Trivalent
public import LeanK6.Rigidity.PeriodMaps.OrderedPrimitives

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000

/-! §4.5. The iterated boundary components of the ordered sphere. Each of
them is given by its marks in a disk and by the homomorphism of its group
to the group of the sphere, which is a relabelling after clutching. The
last leaf of the word stays outside every disk. -/
noncomputable section
namespace LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon Atlas
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open DiskBraids DiskBraids.Cable
open Harmonic

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)

/-- A relabelling after clutching. -/
def Normal {m : ℕ} (φ : Twisted m r →* G) : Prop :=
  ∃ (c : Disk p.length) (β : ℕ → ℕ) (hβ : Cuts β m p.length),
    β m ≤ p.length-1 ∧ φ = (D.at c).comp (band r hβ)

theorem Normal.restrict {m s : ℕ} {φ : Twisted m r →* G} (hφ : Normal D φ) (g : Disk m)
    {γ : ℕ → ℕ} (hγ : Cuts γ s m) :
    Normal D (φ.comp ((conjDisk r g).comp (band r hγ))) := by
  obtain ⟨c,β,hβ,last,rfl⟩ := hφ
  obtain ⟨g',β',hβ',-,top,key⟩ := band_conj (r := r) hβ g
  have hk : Cuts (β' ∘ γ) s p.length :=
    ⟨fun a b hab hb => hβ'.mono _ _ (hγ.mono a b hab hb) ((hγ.le hb le_rfl).trans hγ.last),
      (hβ'.le hγ.last le_rfl).trans hβ'.last⟩
  refine ⟨c*g',β' ∘ γ,hk,?_,?_⟩
  · have := hβ'.le hγ.last le_rfl
    change β' (γ s) ≤ _
    omega
  · apply MonoidHom.ext
    intro x
    have k := DFunLike.congr_fun key (band r hγ x)
    change band r hβ (conjDisk r g (band r hγ x)) = conjDisk r g' (band r hβ' (band r hγ x)) at k
    change D.at c (band r hβ (conjDisk r g (band r hγ x))) = D.at (c*g') (band r hk x)
    rw [k,D.at_mul]
    exact congrArg (fun y => D.at c (conjDisk r g' y)) (DFunLike.congr_fun (band_comp hγ hβ' hk) x)

/-- An iterated boundary component. -/
structure Inner where
  m : ℕ
  two : 2 ≤ m
  hom : Twisted m r →* G
  normal : Normal D hom

/-- The vertices: the ordered sphere and its iterated boundary components. -/
abbrev Vertex := Option (Inner D)

namespace Vertex

def marks : Vertex D → ℕ
  | none => p.length-1
  | some v => v.m

def arity : Vertex D → ℕ
  | none => p.length
  | some v => v.m+1

def group : Vertex D → Type
  | none => D.disk.range
  | some v => Twisted v.m r

instance instGroup : (i : Vertex D) → Group (group D i)
  | none => inferInstanceAs (Group D.disk.range)
  | some v => inferInstanceAs (Group (Twisted v.m r))

/-- The homomorphism to the group of the sphere. -/
def push : (i : Vertex D) → group D i →* G
  | none => D.disk.range.subtype
  | some v => v.hom

/-- The marks of the ordered sphere, the last of them outside the disk. -/
def rootCover : Twisted (p.length-1) r →* D.disk.range :=
  ((D.at 1).comp (band r (outside_cuts p.length))).codRestrict D.disk.range fun x =>
    ⟨conjDisk r 1 (band r (outside_cuts p.length) x),rfl⟩

def cover : (i : Vertex D) → Twisted (marks D i) r →* group D i
  | none => rootCover D
  | some v => MonoidHom.id (Twisted v.m r)

theorem cover_onto : (i : Vertex D) → Function.Surjective (cover D i)
  | none => by
    rintro ⟨_,x,rfl⟩
    obtain ⟨y,hy⟩ := D.outside 1 x
    exact ⟨y,Subtype.ext hy⟩
  | some _ => fun x => ⟨x,rfl⟩

theorem normal : (i : Vertex D) → Normal D ((push D i).comp (cover D i))
  | none => ⟨1,_,outside_cuts p.length,le_rfl,rfl⟩
  | some v => v.normal

variable (hp : 5 ≤ p.length)

include hp in
theorem size : (i : Vertex D) → marks D i+1 = arity D i
  | none => by
    change p.length-1+1 = p.length
    omega
  | some _ => rfl

include hp in
theorem two : (i : Vertex D) → 2 ≤ marks D i
  | none => by
    change 2 ≤ p.length-1
    omega
  | some v => v.two

/-- The component with the distinguished mark, and the other one. -/
def left (i : Vertex D) (d : Partition (arity D i)) : Inner D where
  m := big (size D hp i) d
  two := big_two _ _
  hom := ((push D i).comp (cover D i)).comp ((conjDisk r (position (size D hp i) d).braid).comp
    (outerHom r (split_sum _ d) (split_place _ d) (small_one _ d)))
  normal := (normal D i).restrict D _
    (outer_cuts (split_sum (size D hp i) d) (split_place (size D hp i) d) (small_one (size D hp i) d))

def right (i : Vertex D) (d : Partition (arity D i)) : Inner D where
  m := small (size D hp i) d
  two := small_two _ _
  hom := ((push D i).comp (cover D i)).comp ((conjDisk r (position (size D hp i) d).braid).comp
    (innerHom r (split_sum _ d) (split_place _ d)))
  normal := (normal D i).restrict D _
    (inner_cuts (split_sum (size D hp i) d) (split_place (size D hp i) d))

variable {h : Theory} (M : TwistedSpheres h r) (sem : Semisimple (u.T.comp D.disk))

include M sem hp in
theorem semisimple_cover (i : Vertex D) :
    Semisimple ((u.T.comp (push D i)).comp (cover D i)) := by
  obtain ⟨c,β,hβ,last,e⟩ := normal D i
  rw [MonoidHom.comp_assoc,e]
  exact semisimple_at D M _ sem (two D hp i) hβ last c

include M sem hp in
theorem semisimple_push (i : Vertex D) : Semisimple (u.T.comp (push D i)) :=
  semisimple_range u.T ((push D i).comp (cover D i)) (push D i) (fun a => ⟨cover D i a,rfl⟩)
    (fun b => by
      obtain ⟨a,rfl⟩ := cover_onto D i b
      exact ⟨a,rfl⟩) (semisimple_cover D hp M sem i)

include hp in
/-- §4.5. The three-pointed components have the group of three rotations. -/
theorem trivalent (i : Vertex D) (hi : arity D i = 3) :
    Nonempty (group D i ≃* Node.Three (Four.Root r)) := by
  cases i with
  | none =>
    change p.length = 3 at hi
    omega
  | some v =>
    obtain ⟨m,_,_,_⟩ := v
    change m+1 = 3 at hi
    obtain rfl : m = 2 := by omega
    exact trivalent_group r

include M sem in
/-- Lemma 4.1 on a component. -/
theorem exists_product (i : Vertex D) (d : Partition (arity D i)) :
    Nonempty (ProductForm (((u.pull (push D i)).pull (faceIncl (size D hp i) d (cover D i))).pull
      (faceNode r (size D hp i) d).clutch)) := by
  obtain ⟨x⟩ := M.exists_point _ (big_two (size D hp i) d)
  obtain ⟨y⟩ := M.exists_point _ (small_two (size D hp i) d)
  exact ⟨productForm h (M.str _ (big_two (size D hp i) d)) (M.str _ (small_two (size D hp i) d)) x y _
    (h.semisimple (face_alg M (size D hp i) d (two D hp i)) _ (semisimple_cover D hp M sem i))⟩

/-- §4.5. The tree of the iterated boundary components. -/
def boundary : LiftedBoundary (group D) ℂ (Dual ℂ (invSpace (Label.act (wordOf C p)))) r where
  n := arity D
  stable i := by
    have h₁ := two D hp i
    have h₂ := size D hp i
    omega
  p i := u.pull (push D i)
  semi i := semisimple_push D hp M sem i
  three := trivalent D hp
  left i d := some (left D hp i d)
  right i d := some (right D hp i d)
  size₁ i d := big_size (size D hp i) d
  size₂ i d := small_size (size D hp i) d
  node i d := faceNode r (size D hp i) d
  incl i d := faceIncl (size D hp i) d (cover D i)
  charts i h' s := (exists_charts M (size D hp i) h' (cover D i) (cover_onto D i)
    (u.T.comp (push D i)) s).some
  harmonic i d := (exists_product D hp M sem i d).some
  left_act i d a z :=
    congrArg (fun g => u.act (push D i (cover D i g)) z) (face_left (size D hp i) d a)
  right_act i d b z :=
    congrArg (fun g => u.act (push D i (cover D i g)) z) (face_right (size D hp i) d b)

variable [Fintype ι] (K : RealChambers M)

include hp in
/-- §4.4. The four-valent vertices. -/
theorem quad (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
    (hC : ∀ i, (C i).act T.curl = 1) (i : Vertex D) (hi : arity D i = 4) :
    Nonempty (RawVertex C T (tally p) (centralRows D K sem).rows.primitive (u.pull (push D i))
      ((centralComparisons D K sem).motion hs hC)) := by
  cases i with
  | none =>
    change p.length = 4 at hi
    omega
  | some v =>
    obtain ⟨m,_,φ,hφ⟩ := v
    change m+1 = 4 at hi
    obtain rfl : m = 3 := by omega
    obtain ⟨c,β,hβ,last,e⟩ := hφ
    exact exists_quad D K sem hs hC φ c hβ last e

/-- §§4.2–4.5. The complete family of primitives for one word. -/
def primitives (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
    (hC : ∀ i, (C i).act T.curl = 1) :
    OrderedPrimitives C T p r p.length D.disk.range u law hs hC where
  vertices := Vertex D
  group := group D
  tree := boundary D hp M sem
  central := centralRows D K sem
  fiveGroup := Twisted 4 r
  five := fiveRows D K sem
  compare := centralComparisons D K sem
  four i hi := (quad D hp M sem K hs hC i hi).some
  root := none
  arity := rfl
  ordered := MulEquiv.refl _
  identify := rfl

end Vertex
end LeanK6.PeriodMaps.Family
end
