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

public import LeanK6.Moduli.Stacks.GroupoidEquivalence.Windows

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

def inside (p : Path (P.over x) (P.over y)) (h : P.over x ∈ W.U i)
    (k : P.over y ∈ W.U i) (s : Set.range p ⊆ W.U i) :
    Path (W.atOver h) (W.atOver k) where
  toFun t := ⟨p t,s (mem_range_self t)⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

def along (p : Path (P.over x) (P.over y)) (h : P.over x ∈ W.U i)
    (k : P.over y ∈ W.U i) (s : Set.range p ⊆ W.U i) :=
  (W.inside p h k s).map (W.lift i).continuous

theorem along_over (p : Path (P.over x) (P.over y)) (h : P.over x ∈ W.U i)
    (k : P.over y ∈ W.U i) (s : Set.range p ⊆ W.U i) (t) :
    P.over (W.along p h k s t) = p t := W.project _ _

theorem edge_path (p : Path (P.over x) (P.over y)) (h : P.over x ∈ W.U i)
    (k : P.over y ∈ W.U i) (s : Set.range p ⊆ W.U i) :
    W.edge h k = P.connect (W.back h).symm ≫ P.arc (W.along p h k s) ≫ P.connect (W.back k) := by
  rw [edge,W.part_path (W.inside p h k s)]
  rfl

theorem edge_arc (p : Path x y) (h : P.over x ∈ W.U i) (k : P.over y ∈ W.U i)
    (s : Set.range (p.map P.over.continuous) ⊆ W.U i) :
    W.edge h k = P.arc p := by
  let q := p.map P.over.continuous
  rw [W.edge_path q h k s,
    P.parallel_connect _ p (W.along_over q h k s) (W.back h) (W.back k),
    ← Category.assoc,P.connect_comp,P.connect_self,Category.id_comp]

theorem edge_compare (p : Path (P.over x) (P.over y)) {u v : P.X}
    (q : Path (P.over u) (P.over v)) {g : M.group}
    (e : g • P.over u = P.over x) (f : g • P.over v = P.over y)
    (co : ∀ t, g • q t = p t)
    (h : P.over x ∈ W.U i) (k : P.over y ∈ W.U i) (s : Set.range p ⊆ W.U i)
    (a : P.over u ∈ W.U j) (b : P.over v ∈ W.U j) (t : Set.range q ⊆ W.U j) :
    W.edge h k ≫ P.cross f = P.cross e ≫ W.edge a b := by
  have r : g • P.over (W.lift j (W.atOver a)) = P.over (W.lift i (W.atOver h)) := by
    rw [W.back,W.back,e]
  have l : g • P.over (W.lift j (W.atOver b)) = P.over (W.lift i (W.atOver k)) := by
    rw [W.back,W.back,f]
  have z := P.parallel (W.along p h k s) (W.along q a b t)
    (fun v => by rw [W.along_over,W.along_over,co]) r l
  rw [W.edge_path p h k s,W.edge_path q a b t,Category.assoc,Category.assoc,
    P.connect_cross _ f (f.trans (W.back k).symm),← P.cross_connect l (W.back b),
    ← Category.assoc (P.arc _),z,Category.assoc,
    ← Category.assoc (P.connect _),← Category.assoc (P.cross e),
    P.connect_cross _ r (by rw [W.back,e]),P.cross_connect e _ (by rw [W.back,e])]

theorem overlap (h : P.over x ∈ W.U i) (k : P.over y ∈ W.U i)
    (a : P.over x ∈ W.U j) (b : P.over y ∈ W.U j)
    (d : JoinedIn (W.U i ∩ W.U j) (P.over x) (P.over y)) :
    W.edge h k = W.edge a b := by
  obtain ⟨p,hp⟩ := d
  have u := W.edge_compare p p (one_smul M.group _) (one_smul M.group _) (fun _ => one_smul _ _)
    h k (by rintro _ ⟨t,rfl⟩;exact (hp t).1) a b (by rintro _ ⟨t,rfl⟩;exact (hp t).2)
  rwa [P.cross_one,P.cross_one,Category.id_comp,Category.comp_id] at u

end Windows
end Bridge

end LeanK6.Divisibility.GroupoidEquivalence
end

