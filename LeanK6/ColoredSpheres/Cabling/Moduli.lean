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

public import LeanK6.ColoredSpheres.Cabling.Harmonic
public import LeanK6.ColoredSpheres.Cabling.Rotation
public import LeanK6.ColoredSpheres.Cabling.Clutch
public import LeanK6.Rigidity.PeriodMaps.RawIncidence

@[expose] public section

set_option autoImplicit false

/-!
§§4.1–4.2. The fundamental groups of the stacks of twisted stable spheres
are the parametrized mapping class groups modulo the r-th powers of the
twists. Clutching is algebraic and compatible with refinement of the
stable tree. Algebraic automorphisms permute the markings. We record a
stack by the action of its fundamental group on its universal cover.

The basepoint is the contractible real chamber in which the disk markings
0, 1, ... and the outer mark occur in cyclic order. This chamber is closed
under clutching. The results here assume these geometric properties.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Harmonic
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Pentagon

/-- The spheres with m marks in a disk and one outer mark. -/
structure TwistedSpheres (h : Theory) (r : ℕ) where
  X : ℕ → Type
  [act : ∀ m, MulAction (Twisted m r) (X m)]
  str : ∀ m, 2 ≤ m → h.Str ⟨Twisted m r,X m⟩
  /-- The three-pointed sphere is a gerbe over a point. -/
  point : X 2
  single : ∀ x : X 2, x = point
  /-- Clutching a sphere with s marks into the mark a. -/
  glue : ∀ {t s n a : ℕ}, t+s = n+1 → a < t → X t → X s → X n
  glue_act : ∀ {t s n a : ℕ} (e : t+s = n+1) (ha : a < t) (hs : 1 ≤ s)
    (g : Twisted t r) (k : Twisted s r) (x : X t) (y : X s),
    glue e ha (g • x) (k • y) = clutchHom r e ha hs (g,k) • glue e ha x y
  glue_alg : ∀ {t s n a : ℕ} (e : t+s = n+1) (ha : a < t) (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n),
    h.Alg (h.prod (str t ht) (str s hs)) (str n hn)
      ⟨clutchHom r e ha (by omega),fun x => glue e ha x.1 x.2,
        fun g x => glue_act e ha (by omega) g.1 g.2 x.1 x.2⟩
  /-- Refinement of the tree for nested disks. -/
  nested : ∀ {t s u m l n a b : ℕ} (e₁ : t+s = m+1) (e₂ : m+u = n+1) (e₃ : s+u = l+1)
    (e₄ : t+l = n+1) (ha : a < t) (hb : b < s) (hab : a+b < m) (_ : 1 ≤ u)
    (x : X t) (y : X s) (z : X u),
    glue e₄ ha x (glue e₃ hb y z) = glue e₂ hab (glue e₁ ha x y) z
  /-- Refinement of the tree for disjoint disks. -/
  disjoint : ∀ {t s u m l n a b c : ℕ} (e₁ : t+s = m+1) (e₂ : m+u = n+1) (e₃ : t+u = l+1)
    (e₄ : l+s = n+1) (ha : a < t) (hb : b < t) (ham : a < m) (hc : c < l) (_ : a < b)
    (_ : c+1 = b+u) (_ : 1 ≤ s) (_ : 1 ≤ u) (x : X t) (y : X s) (z : X u),
    glue e₂ ham (glue e₁ hb x y) z = glue e₄ hc (glue e₃ ha x z) y
  /-- Relabelling the marks in the disk by a braid. -/
  move : ∀ {m : ℕ}, Disk m → X m → X m
  move_act : ∀ {m : ℕ} (c : Disk m) (g : Twisted m r) (x : X m),
    move c (g • x) = conjDisk r c g • move c x
  move_alg : ∀ {m : ℕ} (c : Disk m) (hm : 2 ≤ m),
    h.Alg (str m hm) (str m hm) ⟨conjDisk r c,move c,move_act c⟩

attribute [instance] TwistedSpheres.act

namespace TwistedSpheres
variable {h : Theory} {r : ℕ} (M : TwistedSpheres h r)

abbrev cover (m : ℕ) : Cover := ⟨Twisted m r,M.X m⟩

abbrev clutch {t s n a : ℕ} (e : t+s = n+1) (ha : a < t) (hs : 1 ≤ s) :
    Cover.Map ((M.cover t).prod (M.cover s)) (M.cover n) :=
  ⟨clutchHom r e ha hs,fun x => M.glue e ha x.1 x.2,fun g x => M.glue_act e ha hs g.1 g.2 x.1 x.2⟩

/-- A point of the universal cover over a trivalent curve. -/
theorem exists_point (m : ℕ) (hm : 2 ≤ m) : Nonempty (M.X m) := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨M.point⟩
  | succ m hm ih =>
    obtain ⟨x⟩ := ih
    exact ⟨M.glue (t := m) (s := 2) (a := 0) (by omega) (by omega) x M.point⟩

end TwistedSpheres

/-- §4.2. The real chamber of the four-pointed sphere. The four marks are
e, a, b in the disk and c outside, and the interval runs from the
partition ab | ce to bc | ea. The marking rotation reverses it. The
pentagon of five marks is built from it in `LeanK6/ColoredSpheres/Cabling/Corners.lean`. -/
structure RealChambers {h : Theory} {r : ℕ} [NeZero r] (M : TwistedSpheres h r) where
  rot : M.X 3 → M.X 3
  rot_act : ∀ (g : Twisted 3 r) (x : M.X 3), rot (g • x) = turnFour r g • rot x
  rot_alg : h.Alg (M.str 3 (by omega)) (M.str 3 (by omega)) ⟨turnFour r,rot,rot_act⟩
  chamber : unitInterval → M.X 3
  chamber_zero : chamber 0 =
    M.glue (t := 2) (s := 2) (a := 1) (by omega) (by omega) M.point M.point
  chamber_one : chamber 1 =
    M.glue (t := 2) (s := 2) (a := 0) (by omega) (by omega) M.point M.point
  chamber_rot : ∀ t, rot (chamber (unitInterval.symm t)) = chamber t

end LeanK6.PeriodMaps.Harmonic
end
