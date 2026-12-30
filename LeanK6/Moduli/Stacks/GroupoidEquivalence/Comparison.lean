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

public import LeanK6.Moduli.Stacks.GroupoidEquivalence.Coverage

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.GroupoidEquivalence
open CategoryTheory LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical unitInterval
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A : Orbifold.Atlas} {M : Cover} [TopologicalSpace M.space]

open LeanK6.PeriodMaps.Atlas
namespace Bridge
variable (P : Bridge A M) {x y z : P.X} {a b c : A.Obj}

namespace Windows
variable {P} (W : P.Windows) {i j : M.space}

variable [SimplyConnectedSpace M.space] [LocallyPathConnectedSpace M.space] (o : M.space)

variable [ContinuousConstSMul M.group M.space]

include W o in
theorem label_bijective (s t : A.Orb) : Function.Bijective (fun p : s ⟶ t => P.label p) := by
  obtain ⟨x,h⟩ := P.fixed (A.point s)
  obtain ⟨y,k⟩ := P.fixed (A.point t)
  have e : s = P.pt x := (congrArg A.vertex h).symm
  have f : t = P.pt y := (congrArg A.vertex k).symm
  subst s t
  have b := (W.equivalence o x y).bijective
  refine ⟨?_,?_⟩
  · intro u v d
    apply b.1
    change P.relative x y u = P.relative x y v
    change P.label u = P.label v at d
    rw [relative,relative,d]
  · intro g
    obtain ⟨p,hp⟩ := b.2 (P.adjust (P.self x) * g * (P.adjust (P.self y))⁻¹)
    exact ⟨p,mul_left_cancel (mul_right_cancel hp)⟩

include W o in
theorem equivalence_labels : P.labels.IsEquivalence where
  full := ⟨fun {s t} f => (W.label_bijective o s t).2 f⟩
  faithful := ⟨fun {s t} _ _ h => (W.label_bijective o s t).1 h⟩
  essSurj := ⟨fun y => ⟨P.pt (P.atSpace y.lift),⟨asIso (Point.edge _ y 1)⟩⟩⟩

variable (f : M.space → P.X) (h : ∀ a, P.over (f a) = a)

def inverse : Point M ⥤ A.Orb where
  obj p := P.pt (f p.lift)
  map {p q} u := W.route o (f p.lift) (f q.lift) (Point.label u)
  map_id _ := (W.route_one o _ _).trans (W.straight_self o _)
  map_comp _ _ := (W.route_comp o _ _ _ _ _).symm

include h in
theorem inverse_equivalence : (W.inverse o f).IsEquivalence where
  full := ⟨fun {s t} p => ⟨Point.edge s t (P.relative (f s.lift) (f t.lift) p),W.reconstruct o p⟩⟩
  faithful := ⟨fun {s t} _ _ eq => (W.equivalence o (f s.lift) (f t.lift)).symm.injective eq⟩
  essSurj := by
    constructor
    intro y
    obtain ⟨x,hx⟩ := P.fixed (A.point y)
    exact ⟨⟨P.over x⟩,⟨asIso (P.connect (h (P.over x)) ≫ A.jump (eqToHom hx))⟩⟩

def shift (x : P.X) : (W.inverse o f).obj ⟨P.over x⟩ ⟶ P.pt x :=
  W.straight o _ _

include h in
theorem shift_eq (x : P.X) : W.shift o f x = P.connect (h (P.over x)) := W.straight_same o _

theorem read_path (p : P.pt x ⟶ P.pt y) :
    (W.inverse o f).map (Point.edge ⟨P.over x⟩ ⟨P.over y⟩ (P.relative x y p)) ≫ W.shift o f y =
      W.shift o f x ≫ p := by
  change W.route o _ _ _ ≫ W.straight _ _ _ = W.straight _ _ _ ≫ p
  rw [← W.route_one,← W.route_one,W.route_comp,mul_one]
  conv => rhs; rhs; rw [← W.reconstruct o p]
  rw [W.route_comp,one_mul]
  rfl

theorem read_arc (p : Path x y) :
    (W.inverse o f).map (Point.edge ⟨P.over x⟩ ⟨P.over y⟩ 1) ≫ W.shift o f y =
      W.shift o f x ≫ P.arc p := by
  have d := W.read_path o f (P.arc p)
  rwa [arc,P.relative_path] at d

end Windows
end Bridge

end LeanK6.Divisibility.GroupoidEquivalence
end

