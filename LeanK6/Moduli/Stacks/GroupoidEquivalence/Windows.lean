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

public import LeanK6.Moduli.Stacks.GroupoidEquivalence.Moves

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

structure Windows where
  U : M.space → Set M.space
  mem : ∀ i, i ∈ U i
  op : ∀ i, IsOpen (U i)
  simple : ∀ i, SimplyConnectedSpace (U i)
  sub : ∀ i, U i ⊆ P.right.U i

def windows (K : ∀ x : M.space, ∀ s ∈ 𝓝 x,
    ∃ U : Set M.space, x ∈ U ∧ IsOpen U ∧ SimplyConnectedSpace U ∧ U ⊆ s) :
    P.Windows := by
  choose U h k l t using fun i => K i _ ((P.right.op i).mem_nhds (P.right.mem i))
  exact ⟨U,h,k,l,t⟩

def atSpace (a : M.space) := P.right.choose a

theorem over_space (a : M.space) : P.over (P.atSpace a) = a := P.right.apply a

namespace Windows
variable {P} (W : P.Windows) {i j : M.space}

def lift (i : M.space) : C(W.U i,P.X) :=
  ⟨fun a => P.right.s i a.val,
    continuousOn_iff_continuous_domRestrict.mp ((P.right.cont i).mono (W.sub i))⟩

theorem project (i : M.space) (a : W.U i) : P.over (W.lift i a) = a.val :=
  P.right.proj i a.val (W.sub i a.property)

def atOver (h : P.over x ∈ W.U i) : W.U i := ⟨P.over x,h⟩

theorem back (h : P.over x ∈ W.U i) :
    P.over (W.lift i (W.atOver h)) = P.over x := W.project i _

def part (a b : W.U i) : P.pt (W.lift i a) ⟶ P.pt (W.lift i b) :=
  have := W.simple i
  P.arc ((PathConnectedSpace.somePath a b).map (W.lift i).continuous)

theorem part_path {a b : W.U i} (p : Path a b) :
    W.part a b = P.arc (p.map (W.lift i).continuous) := by
  have := W.simple i
  exact P.arc_congr ((SimplyConnectedSpace.paths_homotopic _ p).map (W.lift i))

theorem part_self (a : W.U i) : W.part a a = 𝟙 _ :=
  (W.part_path (Path.refl a)).trans (P.arc_refl _)

theorem part_mul (a b c : W.U i) : W.part a b ≫ W.part b c = W.part a c := by
  have := W.simple i
  let p := PathConnectedSpace.somePath a b
  let q := PathConnectedSpace.somePath b c
  rw [W.part_path p,W.part_path q,W.part_path (p.trans q),Path.map_trans,P.arc_trans]

def edge (h : P.over x ∈ W.U i) (k : P.over y ∈ W.U i) : P.pt x ⟶ P.pt y :=
  P.connect (W.back h).symm ≫ W.part (W.atOver h) (W.atOver k) ≫ P.connect (W.back k)

theorem edge_self (h : P.over x ∈ W.U i) : W.edge h h = 𝟙 _ := by
  rw [edge,W.part_self,Category.id_comp,P.connect_comp,P.connect_self x]

theorem edge_comp (h : P.over x ∈ W.U i) (k : P.over y ∈ W.U i) (l : P.over z ∈ W.U i) :
    W.edge h k ≫ W.edge k l = W.edge h l := by
  simp only [edge,Category.assoc]
  rw [← Category.assoc (P.connect (W.back k)),P.connect_comp,P.connect_self,Category.id_comp,
    ← Category.assoc (W.part _ _),W.part_mul]

theorem edge_same (h : P.over x ∈ W.U i) (k : P.over y ∈ W.U i)
    (e : P.over x = P.over y) : W.edge h k = P.connect e := by
  have t : W.atOver h = W.atOver k := Subtype.ext e
  have aux : ∀ (u v : W.U i) (a : P.over x = P.over (W.lift i u))
      (b : P.over (W.lift i v) = P.over y), u = v →
        P.connect a ≫ W.part u v ≫ P.connect b = P.connect e := by
    rintro u _ a b rfl
    rw [W.part_self,Category.id_comp,P.connect_comp]
  exact aux _ _ _ _ t

theorem edge_relative (h : P.over x ∈ W.U i) (k : P.over y ∈ W.U i) :
    P.relative x y (W.edge h k) = 1 := by
  rw [edge,P.relative_comp,P.relative_connect,P.relative_comp,P.relative_connect,one_mul,mul_one]
  exact P.relative_path _

end Windows
end Bridge

end LeanK6.Divisibility.GroupoidEquivalence
end

