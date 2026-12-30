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

public import LeanK6.Moduli.RootStacks.Rotations.TurnMirror

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Turning
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter
open Refinement

variable {m r : ℕ} {T U : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]
variable {M N : Type} [CommGroup M] [CommGroup N]

def flipTree (T : Tree m) : Tree m := (base T.classOf).out

theorem flip_class (T : Tree m) : (flipTree T).classOf = base T.classOf :=
  Quotient.out_eq _

theorem flip_vertex (S : Cluster m) :
    reverse S ∈ (flipTree T).vertices ↔ S ∈ T.vertices := by
  change reverse S ∈ (flipTree T).classOf.clusters ↔ _
  rw [flip_class]
  exact base_clusters T.classOf S

theorem unflip_vertex (S : Cluster m) :
    S ∈ (flipTree T).vertices ↔ reverse S ∈ T.vertices := by
  simpa only [reverse_reverse] using (flip_vertex (T:=T) (reverse S))

theorem flip_join {i j : Fin m} (h : i ≠ j) :
    (flipTree T).join i j = reverse (T.join i.rev j.rev) := by
  let A : Distance m := ⟨i,j,h⟩
  have a : A.locus (flipTree T).classOf = (flipTree T).join i j := ((flipTree T).fork h).domain
  have b : (revDist A).locus T.classOf = T.join i.rev j.rev := (T.fork (Fin.rev_injective.ne h)).domain
  rw [← a,flip_class,post_locus,b]

theorem flip_locus {q : Curves m} (h : q ∈ T.locus) : base q ∈ (flipTree T).locus := by
  intro i j b
  change _ ⊆ (⟨i,j,b⟩ : Distance m).locus (base q)
  rw [flip_join b,post_locus,reverse_order]
  exact h _ _ (Fin.rev_injective.ne b)

theorem vicinity [NeZero r] {x : Stable m r} (h : x ∈ T.vicinity) :
    mirror x ∈ (flipTree T).vicinity := by
  rw [← mem_locus,mirror_base]
  exact flip_locus (mem_locus.mpr h)

def unflipNode (V : (flipTree T).Node) : T.Node :=
  ⟨⟨reverse V.val.val,(unflip_vertex _).mp V.val.property⟩,mt reverse_top_iff.mp V.property⟩

theorem strict {S T : Cluster m} (h : S ⊂ T) : reverse S ⊂ reverse T :=
  ⟨reverse_order.mpr h.1,mt reverse_order.mp h.2⟩

theorem parent (V : (flipTree T).Node) :
    (T.parent (unflipNode V)).val = reverse ((flipTree T).parent V).val := by
  apply Subset.antisymm
  · exact T.parent_le (unflipNode V)
      (T:=⟨_,(unflip_vertex _).mp ((flipTree T).parent V).property⟩)
      (strict ((flipTree T).parent_above V))
  rw [← reverse_order,reverse_reverse]
  apply (flipTree T).parent_le V (T:=⟨_,(flip_vertex _).mpr (T.parent _).property⟩)
  have e := strict (T.parent_above (unflipNode V))
  exact (show reverse (unflipNode V).val.val = V.val.val from reverse_reverse _ ) ▸ e

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
