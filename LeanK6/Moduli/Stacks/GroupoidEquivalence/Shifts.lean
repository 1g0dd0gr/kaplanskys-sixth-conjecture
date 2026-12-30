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

public import LeanK6.Moduli.Stacks.GroupoidEquivalence.Straight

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

omit [LocallyPathConnectedSpace M.space] in
theorem pass {D : Type} (U : D → Set M.space) (op : ∀ i, IsOpen (U i))
    (cov : ∀ x, ∃ i, x ∈ U i) (R : P.X → P.X → Prop)
    (short : ∀ x y (p : Path (P.over x) (P.over y)) i, Set.range p ⊆ U i → R x y)
    (join : ∀ x y z, R x y → R y z → R x z) (x y : P.X) : R x y := by
  suffices e : ∀ x' y', P.over x' = P.over x → P.over y' = P.over y → R x' y' from e x y rfl rfl
  refine PathClasses.path_induction U op cov
    (fun {s t} _ => ∀ x y, P.over x = s → P.over y = t → R x y)
    ?_ ?_ (fun _ _ _ h => h) (PathConnectedSpace.somePath _ _)
  · intro s t p i h x y hs ht
    exact short x y (p.cast hs ht) i h
  · intro s t u p q h k x y hs hu
    exact join _ (P.atSpace t) _ (h x _ hs (P.over_space t)) (k _ y (P.over_space t) hu)

theorem straight_relative (x y : P.X) : P.relative x y (W.straight o x y) = 1 := by
  refine pass W.U W.op (fun x => ⟨_,W.mem x⟩) (fun x y => P.relative x y (W.straight o x y) = 1)
    ?_ ?_ x y
  · intro x y p i h
    obtain ⟨a,b⟩ := path_endpoints p h
    rw [W.straight_edge o a b,W.edge_relative]
  · intro x y z h k
    rw [← W.straight_comp o x y z,P.relative_comp,h,k,one_mul]

variable [ContinuousConstSMul M.group M.space]

theorem straight_cross {u v : P.X} {g : M.group}
    (e : g • P.over u = P.over x) (f : g • P.over v = P.over y) :
    W.straight o x y ≫ P.cross f = P.cross e ≫ W.straight o u v := by
  let U (i : M.space × M.space) := ((g • ·) ⁻¹' W.U i.1) ∩ W.U i.2
  have op (i) : IsOpen (U i) := ((W.op _).preimage (continuous_const_smul _)).inter (W.op _)
  have cov (s : M.space) : ∃ i, s ∈ U i := ⟨(g • s,s),W.mem _,W.mem _⟩
  let R (u v : P.X) := ∀ (x y : P.X) (e : g • P.over u = P.over x)
    (f : g • P.over v = P.over y), W.straight o x y ≫ P.cross f = P.cross e ≫ W.straight o u v
  refine pass U op cov R ?_ ?_ u v x y e f
  · rintro u v p ⟨i,j⟩ h x y e f
    let q := (p.map (continuous_const_smul g)).cast e.symm f.symm
    have a : Set.range p ⊆ W.U j := h.trans inter_subset_right
    have b : Set.range q ⊆ W.U i := by
      rintro _ ⟨t,rfl⟩
      exact (h (mem_range_self t)).1
    obtain ⟨j₁,j₂⟩ := path_endpoints p a
    obtain ⟨i₁,i₂⟩ := path_endpoints q b
    rw [W.straight_edge o i₁ i₂,W.straight_edge o j₁ j₂]
    exact W.edge_compare q p e f (fun _ => rfl) i₁ i₂ b j₁ j₂ a
  · intro u w v h k x y e f
    let z := P.atSpace (g • P.over w)
    have d : g • P.over w = P.over z := (P.over_space _).symm
    rw [← W.straight_comp o x z y,Category.assoc,k z y d f,← Category.assoc,h x z e d,
      Category.assoc,W.straight_comp]

end Windows
end Bridge

end LeanK6.Divisibility.GroupoidEquivalence
end

